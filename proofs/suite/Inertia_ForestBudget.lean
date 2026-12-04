import Inertia_ForestChoice
open Finset
namespace SparseHalfSuite.PentagonForest
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def debit (R : Rooting I) (a b : I) := R.parent b≠b ∧
  (a=R.parent b ∨ (R.parent b≠R.root b ∧ a=R.root b))

instance (R : Rooting I) (a b : I) : Decidable (debit R a b) := Classical.propDecidable _
omit [Fintype I] [DecidableEq I] in
theorem debit_exclusive (R : Rooting I) (a b : I) (used : debit R a b) : a≠b ∧ ¬debit R b a := by
  obtain ⟨mb,par|⟨_,root⟩⟩ := used
  · subst a
    refine ⟨mb,?_⟩;rintro ⟨ma,pp|⟨_,rt⟩⟩
    · have h := R.earlier _ ma;rw [←pp] at h;exact (not_lt_of_ge (R.earlier _ mb).le) h
    · rw [R.component] at rt;exact mb ((R.stationary b).mpr rt.symm)
  · subst a
    have rr := (R.stationary _).mpr (R.root_id b)
    refine ⟨fun eq=>mb ((R.stationary b).mpr eq),fun h=>h.1 rr⟩

def allowance (R : Rooting I) (p : I→ℝ) (i : I) : ℝ :=
  if R.parent i=i then 0 else (if R.parent i=R.root i then 4 else 7)*p (R.parent i)*p i

theorem child_allowance (R : Rooting I) (p : I→ℝ) (p0 : ∀ i,0≤p i)
    (top : ∀ i,p i≤p (R.root i)) (j : I) :
    allowance R p j≤4*(∑ i,if debit R i j then p i*p j else 0) := by
  classical
  by_cases root : R.parent j=j
  · simp [allowance,debit,root]
  · by_cases shallow : R.parent j=R.root j
    · have moving : R.root j≠j := fun e=>root (shallow.trans e)
      have cond i : debit R i j ↔ i=R.parent j := by simp [debit,shallow,moving]
      simp only [allowance,if_neg root,if_pos shallow,cond,sum_ite_eq',mem_univ,ite_true]
      linarith
    · have cond (i : I) : (if debit R i j then p i*p j else 0)=
          (if i=R.parent j then p i*p j else 0)+(if i=R.root j then p i*p j else 0) := by
        by_cases a : i=R.parent j <;> by_cases b : i=R.root j
        all_goals first | exact False.elim (shallow (a.symm.trans b)) | simp [debit,root,shallow,Ne.symm shallow,a,b]
      simp only [allowance,if_neg root,if_neg shallow,cond,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      have big := top (R.parent j);rw [R.component] at big
      nlinarith only [mul_le_mul_of_nonneg_right big (p0 j),mul_nonneg (p0 (R.root j)) (p0 j)]

theorem forest_budget (R : Rooting I) (p : I→ℝ) (p0 : ∀ i,0≤p i)
    (top : ∀ i,p i≤p (R.root i)) :
    2*(∑ i,(p i)^2)+(∑ j,allowance R p j)≤2*(∑ i,p i)^2 := by
  classical
  let d a b := if debit R a b then p a*p b else 0
  have point a b : d a b+d b a+(if a=b then (p a)^2 else 0)≤p a*p b := by
    by_cases h : debit R a b
    · obtain ⟨ne,off⟩ := debit_exclusive R a b h;simp [d,h,off,ne]
    · by_cases o : debit R b a
      · obtain ⟨ne,_⟩ := debit_exclusive R b a o;simp [d,h,o,ne.symm,mul_comm]
      · by_cases eq : a=b
        · subst b;simp [d,h,sq]
        · simp [d,h,o,eq,mul_nonneg (p0 a) (p0 b)]
  have sum := sum_le_sum (s:=univ) (fun a _=>sum_le_sum (s:=univ) (fun b _=>point a b))
  have edge := sum_le_sum (s:=univ) (fun j _=>child_allowance R p p0 top j)
  change (∑ j,allowance R p j)≤∑ j,4*∑ i,d i j at edge
  rw [←mul_sum,sum_comm (f:=fun i j=>d j i)] at edge
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,←mul_sum,←sum_mul] at sum
  have equal : (∑ a,∑ b,d b a)=∑ a,∑ b,d a b := sum_comm
  nlinarith only [edge,sum,equal]
end
end SparseHalfSuite.PentagonForest
#print axioms SparseHalfSuite.PentagonForest.debit_exclusive
#print axioms SparseHalfSuite.PentagonForest.child_allowance
#print axioms SparseHalfSuite.PentagonForest.forest_budget
