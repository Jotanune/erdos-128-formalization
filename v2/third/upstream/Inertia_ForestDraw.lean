import Inertia_ForestEnergy
import Inertia_ForestBudget
open Finset R3Spectral
namespace SparseHalfSuite.PentagonForest
open PivotCensus Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def draw (R : Rooting I) (m : I→Fin 5→Fin 32) (p : I→ℝ) (k : Fin 5) (flip : Bool) (z : I×Fin 5) :=
  let state := plan R m k z.1
  take (p z.1) (if flip then -state.2 else state.2) state.1 z.2

theorem draw_half (R : Rooting I) (m : I→Fin 5→Fin 32) {p : I→ℝ} (hp : capacities p)
    (k : Fin 5) (flip : Bool) : draw R m p k flip∈halves (fun z=>p z.1/5) ∧
    ∀ i,energy modelKernel (fun s=>draw R m p k flip (i,s))=p i^2/50 := by
  let a := plan R m k
  let sign i := if flip then -(a i).2 else (a i).2
  have good i : sign i=1 ∨ sign i= -1 := by
    rcases valid_sign R m k i with h|h <;> cases flip <;> simp [sign,a,h]
  have info i := piece_half _ (hp.1 i) _ (good i) (a i).1
  refine ⟨⟨fun z=>(info z.1).1 z.2,?_⟩,fun i=>(info i).2.2⟩
  rw [Fintype.sum_prod_type]
  change (∑ i,∑ s,take (p i) (sign i) (a i).1 s)=1/2
  simp_rw [fun i=>(info i).2.1];simp only [div_eq_mul_inv,←sum_mul,hp.2]

omit [Fintype I] in theorem draw_mean (R : Rooting I) (m : I→Fin 5→Fin 32) (p : I→ℝ) (z : I×Fin 5) :
    (∑ k,(draw R m p k false z+draw R m p k true z))/10=p z.1/10 := by
  have pair (k : Fin 5) : draw R m p k false z+draw R m p k true z=p z.1/5 := by
    simp [draw,take];ring
  simp only [pair,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];norm_num;ring

def edgeBill (R : Rooting I) (m : I→Fin 5→Fin 32) (p : I→ℝ) (k : Fin 5) (flip : Bool) (j : I) :=
  if R.parent j=j then 0 else crossing (m j) (fun s=>draw R m p k flip (R.parent j,s)) (fun t=>draw R m p k flip (j,t))

set_option maxHeartbeats 450000 in theorem per_child (R : Rooting I) (m : I→Fin 5→Fin 32) {p : I→ℝ} (hp : capacities p) (j : I)
    (summary : (table dots sizes (encode (m j))).1≤20 ∧ (table dots sizes (encode (m j))).2≤7) :
    (∑ k,(edgeBill R m p k false j+edgeBill R m p k true j))≤allowance R p j/10 := by
  by_cases root : R.parent j=j
  · simp [edgeBill,allowance,root]
  let d := p (R.parent j)*p j/50
  have d0 : 0≤d := div_nonneg (mul_nonneg (hp.1 _) (hp.1 _)) (by norm_num)
  let a k := plan R m k (R.parent j)
  let L (k : Fin 5) : ℝ := bill (encode (m j)) (a k).1.val
  have bound k : edgeBill R m p k false j+edgeBill R m p k true j≤d*L k := by
    have e := per_edge (m j) _ _ (hp.1 (R.parent j)) (hp.1 j) (a k) (plan R m k j) (actual_bill R m k root)
    simp only [edgeBill,if_neg root]
    exact e.trans_eq (by dsimp only [d,L];ring)
  have st := per_pivot summary
  have mean := sum_le_sum (s:=univ) (fun k _=>bound k)
  rw [←mul_sum] at mean
  by_cases shallow : R.parent j=R.root j
  · have fixed : R.parent (R.parent j)=R.parent j := (R.stationary _).mpr ((R.component j).trans shallow.symm)
    have eq (k : Fin 5) : L k=(bill (encode (m j)) k.val:ℝ) := by dsimp only [L,a];rw [plan_root R m k fixed]
    have s : (∑ k,L k)≤20 := by simp_rw [eq];exact_mod_cast st.1
    have max := mul_le_mul_of_nonneg_left s d0;dsimp [d] at max
    simp only [allowance,if_neg root,if_pos shallow]
    exact mean.trans (max.trans_eq (by ring))
  · have localBound k : L k≤7 := by dsimp only [L];exact_mod_cast st.2 (a k).1
    have s := sum_le_sum (s:=univ) (fun k _=>localBound k)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    have max := mul_le_mul_of_nonneg_left s d0
    simp only [allowance,if_neg root,if_neg shallow]
    exact mean.trans (max.trans_eq (by dsimp only [d];ring))
end
end SparseHalfSuite.PentagonForest
#print axioms SparseHalfSuite.PentagonForest.draw_half
#print axioms SparseHalfSuite.PentagonForest.draw_mean
#print axioms SparseHalfSuite.PentagonForest.per_child
