import Main_RegionalTraces
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def starting (E : I→I→Prop) [DecidableRel E] (w : V I) (X : Finset I) : Finset I :=
  Xᶜ.filter fun i=>8*value w X/17<value w (traceRow E X i)

def nextSet (E : I→I→Prop) [DecidableRel E] (w : V I) (threshold : ℝ) (s : Finset I) : Finset I :=
  s.filter fun i=>threshold<value w (traceRow E s i)

def peeled (E : I→I→Prop) [DecidableRel E] (w : V I) (X : Finset I) : Finset I :=
  let R := starting E w X
  (nextSet E w (2*value w R/19))^[R.card] R

omit [Fintype I] [DecidableEq I] in theorem descending {f : Finset I→Finset I} (sub : ∀ s,f s⊆s)
    (s : Finset I) (n : ℕ) : f^[n] s⊆s := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'];exact (sub _).trans ih

omit [Fintype I] [DecidableEq I] in theorem reaches_fixed {f : Finset I→Finset I} (sub : ∀ s,f s⊆s)
    (s : Finset I) (n : ℕ) (enough : s.card≤n) : f (f^[n] s)=f^[n] s := by
  induction n generalizing s with
  | zero =>
    have empty : s=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero enough)
    rw [empty];exact Subset.antisymm (sub ∅) (empty_subset _)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases eq : f s=s
    · have stay (k : ℕ) : f^[k] s=s := by
        induction k with
        | zero => rfl
        | succ k h => rw [Function.iterate_succ_apply',h,eq]
      rw [eq,stay,eq]
    · have less := card_lt_card (ssubset_of_subset_of_ne (sub s) eq)
      exact ih (f s) (by omega)

theorem peeled_properties (E : I→I→Prop) [DecidableRel E] (w : V I) (X : Finset I) :
    Disjoint X (peeled E w X) ∧ ∀ i∈peeled E w X,
      8*value w X/17<value w (traceRow E X i) ∧
      2*value w (starting E w X)/19<value w (traceRow E (peeled E w X) i) := by
  let R := starting E w X
  let f := nextSet E w (2*value w R/19)
  have sub (s : Finset I) : f s⊆s := filter_subset _ _
  have incl : peeled E w X⊆R := descending sub R R.card
  have fixed : f (peeled E w X)=peeled E w X := reaches_fixed sub R R.card le_rfl
  refine ⟨disjoint_left.mpr fun i hi hk=>(mem_compl.mp (mem_filter.mp (incl hk)).1) hi,?_⟩
  intro i hi
  have stable : i∈f (peeled E w X) := fixed.symm ▸ hi
  exact ⟨(mem_filter.mp (incl hi)).2,(mem_filter.mp stable).2⟩
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.descending
#print axioms SparseHalfSuite.TraceCut.reaches_fixed
#print axioms SparseHalfSuite.TraceCut.peeled_properties

