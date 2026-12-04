import Rigidity_RowPairs
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}

omit [DecidableEq I] in theorem mass_mono (nn : ∀ i,0≤w i) {s t : Finset I} (h : s⊆t) : value w s≤value w t :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _=>nn i)

theorem mass_union (nn : ∀ i,0≤w i) (s t : Finset I) : value w (s∪t)≤value w s+value w t := by
  have split : (s\t)∪t=s∪t := by ext i;simp
  have dis : Disjoint (s\t) t := disjoint_left.mpr fun _ h h'=> (mem_sdiff.mp h).2 h'
  rw [←split,show value w ((s\t)∪t)=value w (s\t)+value w t from sum_union dis]
  exact add_le_add_right (mass_mono nn sdiff_subset) _

theorem difference_chain (nn : ∀ i,0≤w i) (s t v : Finset I) :
    value w (s\v)≤value w (s\t)+value w (t\v) := by
  apply (mass_mono nn (t:=(s\t)∪(t\v)) ?_).trans (mass_union nn _ _)
  intro i hi
  by_cases mid : i∈t
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mid,(mem_sdiff.mp hi).2⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,mid⟩)

omit [DecidableEq I] in theorem traces_disjoint (sy : Symmetric E) (tf : TriangleFree E) (X : Finset I)
    {a b : I} (edge : E a b) : Disjoint (traceRow E X a) (traceRow E X b) :=
  disjoint_left.mpr fun j ha hb=>tf a b j edge (mem_filter.mp hb).2 (sy (mem_filter.mp ha).2)

theorem trace_step (sy : Symmetric E) (tf : TriangleFree E) (nn : ∀ i,0≤w i)
    (X : Finset I) {a b c : I} (ab : E a b) (bc : E b c) :
    value w (traceRow E X c \ traceRow E X a) ≤
      value w X-value w (traceRow E X a)-value w (traceRow E X b) := by
  let A := traceRow E X a
  let B := traceRow E X b
  let C := traceRow E X c
  have sep : Disjoint A B := traces_disjoint sy tf X ab
  have cb : Disjoint B C := traces_disjoint sy tf X bc
  have dis : Disjoint (C\A) (A∪B) := by
    refine disjoint_left.mpr fun i hi hu=>?_
    rcases mem_union.mp hu with left|right
    · exact (mem_sdiff.mp hi).2 left
    · exact disjoint_left.mp cb right (mem_sdiff.mp hi).1
  have side : (C\A)∪(A∪B)⊆X :=
    union_subset (sdiff_subset.trans (filter_subset _ _)) (union_subset (filter_subset _ _) (filter_subset _ _))
  have bnd := mass_mono nn side
  change value w (C\A) ≤ value w X-value w A-value w B
  unfold value at *
  rw [sum_union dis,sum_union sep] at bnd
  linarith

theorem triple_overlap (nn : ∀ i,0≤w i) {B a b c : Finset I} {m : ℝ} (aB : a⊆B)
    (bB : b⊆B) (cB : c⊆B) (small : value w B≤3*m) (la : m<value w a)
    (lb : m<value w b) (lc : m<value w c) (ab : Disjoint a b) (ac : Disjoint a c) :
    ¬Disjoint b c := by
  intro bc
  have dis : Disjoint (a∪b) c := disjoint_union_left.mpr ⟨ac,bc⟩
  have total := mass_mono nn (union_subset (union_subset aB bB) cB)
  unfold value at *
  rw [sum_union dis,sum_union ab] at total
  linarith

theorem two_overlap (nn : ∀ i,0≤w i) {B a b : Finset I} (aB : a⊆B)
    (bB : b⊆B) (la : value w B/2<value w a) (lb : value w B/2<value w b) :
    ¬Disjoint a b := by
  intro dis
  have cap := mass_mono nn (union_subset aB bB)
  unfold value at *
  rw [sum_union dis] at cap
  linarith
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.mass_mono
#print axioms SparseHalfSuite.TraceCut.mass_union
#print axioms SparseHalfSuite.TraceCut.difference_chain
#print axioms SparseHalfSuite.TraceCut.traces_disjoint
#print axioms SparseHalfSuite.TraceCut.trace_step
#print axioms SparseHalfSuite.TraceCut.triple_overlap
#print axioms SparseHalfSuite.TraceCut.two_overlap

