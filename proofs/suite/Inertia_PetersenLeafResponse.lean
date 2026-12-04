import Inertia_PetersenLightLeaf
import Inertia_PetersenRootDraw
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section
attribute [local instance] Classical.propDecidable

def pointFour (C : Fin 10→Fin 10→Bool) := ∀ i,∃ j,handCross C i j≤4

theorem optimal_leaf_mean (C : Fin 10→Fin 10→Bool) (pick : Fin 60→Fin 60) {a b k : ℝ}
    (prod : 0≤a*b) (cap : average uniformHand (fun i=>interfaceCost (panelMatrix C) (hand i) (hand (pick i)))≤k) :
    average uniformHand (fun i=>leafBill (panelMatrix C) a b i (hand (pick i)))≤a*b*k+2*b^2 := by
  let f i := a*b*interfaceCost (panelMatrix C) (hand i) (hand (pick i))
  let g (_ : Fin 60) := b^2*2
  have eq : (fun i=>leafBill (panelMatrix C) a b i (hand (pick i)))=f+g := by
    funext i;change _=f i+g i;simp only [leafBill,interior_hand,f,g]
  rw [eq,map_add];dsimp only [f,g];rw [avg_scale,avg_constant uniformHand uniform_hand_law]
  linarith only [mul_le_mul_of_nonneg_left cap prod]

/-- A zero panel is allowed. Only a genuinely cubic heavy panel without a
pointwise four-edge response incurs the one-fifth mean surcharge. -/
theorem leaf_response (table : CubicPanelCensus) (C : Fin 10→Fin 10→Bool)
    (allowed : CubicPanel C ∨ ∀ s t,C s t=false) {a b : ℝ} (an : 0≤a) (bn : 0≤b) :
    ∃ choice : Fin 60→V (Fin 10),(∀ i,Five (choice i)) ∧
        average uniformHand (fun i=>leafBill (panelMatrix C) a b i (choice i))≤
        4*a*b+2*b^2+(if a<6*b ∧ ¬pointFour C then a*b/5 else 0) := by
  classical
  by_cases point : pointFour C
  · have witness := point
    choose take ok using witness
    have cap := average_cap uniformHand uniform_hand_law
      (fun i=>interfaceCost (panelMatrix C) (hand i) (hand (take i))) 4 (fun i _=>by
        change interfaceCost (panelMatrix C) (hand i) (hand (take i))≤4
        rw [←cast_hand_cross];exact_mod_cast ok i)
    refine ⟨fun i=>hand (take i),fun i=>hand_five _,?_⟩
    simp only [point,not_true_eq_false,and_false,if_false,add_zero]
    linarith only [optimal_leaf_mean C take (mul_nonneg an bn) cap]
  · have c : CubicPanel C := allowed.resolve_right (fun empty=>point (fun i=>⟨0,by simp [handCross,panelBits,empty]⟩))
    by_cases large : a<6*b
    · obtain ⟨take,mean⟩ := receipt_response (panel_response_of_census table c).1
      refine ⟨fun i=>hand (take i),fun i=>hand_five _,?_⟩
      rw [if_pos ⟨large,point⟩]
      linarith only [optimal_leaf_mean C take (mul_nonneg an bn) mean]
    · rw [if_neg (fun h=>large h.1),add_zero]
      exact light_leaf_response table c bn (le_of_not_gt large)

theorem allowed_seven {C : Fin 10→Fin 10→Bool} (c : CubicPanel C ∨ ∀ s t,C s t=false) (i : Fin 60) :
    ∃ j,handCross C i j≤7 := c.elim (fun h=>fixed_hand_seven C h.1 i)
      (fun empty=>⟨0,by simp [handCross,panelBits,empty]⟩)
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.optimal_leaf_mean
#print axioms SparseHalfSuite.PetersenPieces.leaf_response
#print axioms SparseHalfSuite.PetersenPieces.allowed_seven
