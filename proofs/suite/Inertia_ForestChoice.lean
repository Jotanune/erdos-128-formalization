import Inertia_PivotSelection
open Finset
namespace SparseHalfSuite.PentagonForest
open PivotCensus
noncomputable section

/-- Root and parent data for the components of a finite rooted forest. -/
structure Rooting (I : Type) where
  parent : I→I
  root : I→I
  depth : I→ℕ
  root_id : ∀ i,root (root i)=root i
  stationary : ∀ i,parent i=i ↔ root i=i
  component : ∀ i,root (parent i)=root i
  earlier : ∀ i,parent i≠i → depth (parent i)<depth i

abbrev Pivot := Fin 5×ℤ

def bestChild (m : Fin 5→Fin 32) (k : Fin 5) : Pivot :=
  let j := Classical.choose (pivot_choice m k)
  let ε := Classical.choose (Classical.choose_spec (pivot_choice m k))
  (j,ε)

theorem child_bill (m : Fin 5→Fin 32) (k : Fin 5) :
    let a := bestChild m k
    (a.2=1 ∨ a.2= -1) ∧ (∑ s,∑ t,entry m s t)+a.2*(∑ s,∑ t,dir k s*(entry m s t*dir a.1 t))≤(bill (encode m) k.val:ℤ) :=
  Classical.choose_spec (Classical.choose_spec (pivot_choice m k))

variable {I : Type} [DecidableEq I]

def plan (R : Rooting I) (m : I→Fin 5→Fin 32) (k : Fin 5) (i : I) : Pivot :=
  if _h : R.parent i=i then (k,1) else
    let prev := plan R m k (R.parent i)
    let next := bestChild (m i) prev.1
    (next.1,prev.2*next.2)
termination_by R.depth i
decreasing_by exact R.earlier i _h

theorem plan_root (R : Rooting I) (m : I→Fin 5→Fin 32) (k : Fin 5) {i : I}
    (root : R.parent i=i) : plan R m k i=(k,1) := by rw [plan,dif_pos root]

theorem plan_child (R : Rooting I) (m : I→Fin 5→Fin 32) (k : Fin 5) {i : I} (edge : R.parent i≠i) :
    let a := plan R m k (R.parent i)
    let b := bestChild (m i) a.1
    plan R m k i=(b.1,a.2*b.2) := by
  dsimp only
  conv_lhs => rw [plan,dif_neg edge]

theorem valid_sign (R : Rooting I) (m : I→Fin 5→Fin 32) (k : Fin 5) (i : I) :
    (plan R m k i).2=1 ∨ (plan R m k i).2= -1 := by
  induction i using (measure R.depth).wf.induction with
  | h i ih =>
    by_cases root : R.parent i=i
    · simp [plan_root R m k root]
    · have h := ih (R.parent i) (R.earlier i root)
      have ch := (child_bill (m i) (plan R m k (R.parent i)).1).1
      rw [plan_child R m k root]
      rcases h with p|p <;> rcases ch with t|t <;> simp [p,t]

theorem actual_bill (R : Rooting I) (m : I→Fin 5→Fin 32) (k : Fin 5) {i : I} (edge : R.parent i≠i) :
    let a := plan R m k (R.parent i)
    let b := plan R m k i
    (∑ s,∑ t,entry (m i) s t)+a.2*b.2*(∑ s,∑ t,dir a.1 s*(entry (m i) s t*dir b.1 t))
      ≤(bill (encode (m i)) a.1.val:ℤ) := by
  dsimp only;rw [plan_child R m k edge]
  have pay := (child_bill (m i) (plan R m k (R.parent i)).1).2
  rcases valid_sign R m k (R.parent i) with h|h <;> simp only [h,one_mul,neg_one_mul,neg_neg] <;> exact pay
end
end SparseHalfSuite.PentagonForest
#print axioms SparseHalfSuite.PentagonForest.child_bill
#print axioms SparseHalfSuite.PentagonForest.plan_root
#print axioms SparseHalfSuite.PentagonForest.plan_child
#print axioms SparseHalfSuite.PentagonForest.valid_sign
#print axioms SparseHalfSuite.PentagonForest.actual_bill
