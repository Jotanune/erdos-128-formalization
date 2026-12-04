import Main_ColoredRootDraw
import Main_ColoredCycleRows
import Main_MinCut
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section

def rootAnchor (side other edge : Bool) (a : ColourSix) : ℝ :=
  if a.1 0=side ∧ a.1 3=other ∧ a.2 0 3=edge then 1 else 0
def rootFloor (side other edge : Bool) (T : ℝ) (a : ColourSix) : ℝ :=
  rootAnchor side other edge a*(bit (a.2 0 1)-4*T)
def rootCross (side other edge : Bool) (T : ℝ) (a : ColourSix) : ℝ :=
  rootAnchor side other edge a*((if a.1 1=(!side) then bit (a.2 0 1) else 0)-2*T)
def rootWindow (side other edge : Bool) (cap T : ℝ) (a : ColourSix) : ℝ :=
  rootAnchor side other edge a*(cap-bit (a.2 0 1))*(bit (a.2 0 2)-4*T)

variable {I : Type} [Fintype I] [DecidableEq I]
omit [DecidableEq I] in
theorem integrated_root_factors (w : V I) (hw : capacities w) (a b d : I→I→ℝ)
    (an : ∀ i j,0≤a i j)
    (nn : ∀ i, (∃ j,0<a i j) → 0≤average w (b i) ∧ 0≤average w (d i)) :
    0≤average (sample w 6) (fun u=>a (u 0) (u 3)*b (u 0) (u 1)*d (u 0) (u 2)) := by
  rw [root_pair_integration w hw]
  apply sum_nonneg;intro i _
  apply mul_nonneg (hw.1 i)
  by_cases live : ∃ j,0<a i j
  · have weight : 0≤average w (a i):=sum_nonneg fun j _=>mul_nonneg (hw.1 j) (an i j)
    exact mul_nonneg (mul_nonneg weight (nn i live).1) (nn i live).2
  · have zero (j : I) : a i j=0:=le_antisymm (le_of_not_gt fun h=>live ⟨j,h⟩) (an i j)
    simp [average,zero]

theorem root_side_prices (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (sy : Symmetric E) (ir : Irreflexive E) (hm : ∀ p,capacities p → beta (matrixOf E) p≤beta (matrixOf E) w)
    (positive : ∀ i,0<w i) (minimal : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    {T : ℝ} (bad : T≤beta (matrixOf E) w) (i : I) :
    4*T≤row (matrixOf E) w i ∧ 2*T≤row (matrixOf E) (shore w (if i∈S then Sᶜ else S)) i := by
  let A:=matrixOf E
  have sym : symm A := by
    intro i j;by_cases e : E i j
    · simp [A,matrixOf,e,sy e]
    · simp [A,matrixOf,e,show ¬E j i from fun h=>e (sy h)]
  have zero : A i i=0:=by simp [A,matrixOf,ir i]
  have nonneg (i j : I):0≤A i j:=by unfold A matrixOf;split <;> norm_num
  have floor := maximizer_degree_floor sym nonneg hw hm i zero (positive i)
  have low : 4*T≤row A w i:=by linarith only [floor,bad]
  refine ⟨low,?_⟩
  by_cases side : i∈S
  · rw [if_pos side]
    have min' (U : Finset I) : insideCost A w Sᶜ ≤ insideCost A w U := by
      have bound:=minimal U
      simpa only [insideCost,compl_compl,add_comm] using bound
    have cap:=mincut_crossing sym zero (s:=Sᶜ) (fun h=>Finset.mem_compl.mp h side) (positive i) min'
    linarith only [low,cap]
  · rw [if_neg side]
    have cap:=mincut_crossing sym zero side (positive i) minimal
    linarith only [low,cap]

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.integrated_root_factors
#print axioms SparseHalfSuite.ColoredCuts.root_side_prices
