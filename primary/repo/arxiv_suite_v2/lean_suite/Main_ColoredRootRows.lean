import Main_ColoredRootPrices
import Main_ColoredSwapPrice
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem rooted_swap (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (minimal : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    (side other edge : Bool) :
    0≤average (sample w 6) (fun u=>swapRow side other edge (observation E S u)) := by
  let A:=matrixOf E
  let a:=anchorAt E S side other edge
  let g (i j : I):=swappedShore E S i j
  let f (i j : I) (p : I×I):=a i j*(insideFlag A (g i j) p-insideFlag A S p)
  have mem (i j k : I) : decide (k∈g i j)=swapColour (decide (E i k)) (decide (E j k)) (decide (k∈S)) := by
    simp [g,swappedShore]
  have same i j : bit (decide (E i j))=A i j := by by_cases h : E i j <;> simp [A,bit,matrixOf,h]
  have point (u : Fin 6→I) : f (u 0) (u 3) (u 1,u 2)=swapRow side other edge (observation E S u) := by
    dsimp only [f,swapRow,observation,rootAnchor,insideFlag,a,anchorAt]
    rw [mem,mem,same]
  simp_rw [←point,two_root_integral w hw]
  apply sum_nonneg;intro p _
  apply mul_nonneg ((product_probability hw hw).1 p)
  have weight : 0≤a p.1 p.2 := by dsimp [a,anchorAt];split <;> norm_num
  change 0≤average (productLaw w w) (fun k=>a p.1 p.2*(insideFlag A (g p.1 p.2) k-insideFlag A S k))
  rw [avg_scale]
  apply mul_nonneg weight
  change 0≤average (productLaw w w) (insideFlag A (g p.1 p.2)-insideFlag A S)
  rw [map_sub,inside_flag_price A w hw,inside_flag_price A w hw]
  exact sub_nonneg.mpr (minimal _)

theorem ordered_root_rows (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (sy : Symmetric E) (ir : Irreflexive E) (hm : ∀ p,capacities p → beta (matrixOf E) p≤beta (matrixOf E) w)
    (positive : ∀ i,0<w i) (minimal : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    {T cap : ℝ} (bad : T≤beta (matrixOf E) w) (upper : ∀ i,row (matrixOf E) w i≤cap)
    (key : (Fin 6→I)→K) (rep : K→ColourSix)
    (model : ∀ u,∃ s,observation E S u=renameSix (rep (key u)) s) (side other edge : Bool) :
    let price (F : ColourSix→ℝ):=average (typeMass (sample w 6) key) (fun k=>featureMean F (rep k))
    0≤price (rootFloor side other edge T) ∧ 0≤price (rootCross side other edge T) ∧
    0≤price (rootWindow side other edge cap T) ∧ 0≤price (swapRow side other edge) := by
  dsimp only
  simp_rw [feature_transfer E S w key rep model]
  obtain ⟨floor,cross,window⟩:=root_observables E S w hw sy ir hm positive minimal bad upper side other edge
  exact ⟨floor,cross,window,rooted_swap E S w hw minimal side other edge⟩
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.rooted_swap
#print axioms SparseHalfSuite.ColoredCuts.ordered_root_rows
