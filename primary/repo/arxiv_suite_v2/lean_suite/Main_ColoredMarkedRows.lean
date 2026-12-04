import Main_ColoredMarkedMass
import Main_ColoredMarkedPurchases
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem physical_marked_rows (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (tf : R4Sphere.TF (matrixOf E)) (T : ℝ) (tp : 0<T) (bad : T≤beta (matrixOf E) w) (xs : value w S<1/2)
    (key : (Fin 6→I)→K) (rep : K→MarkedSix)
    (model : ∀ z,∃ s : Equiv.Perm (Fin 6),markObservation E S (majorityMark (matrixOf E) w S) z=markedPull (rep (key z)) s) :
    let U:=majorityMark (matrixOf E) w S
    let k:=1/2-value w S
    let price (F : MarkedSix→ℝ):=average (typeMass (sample w 6) key) (fun d=>markedMean F (rep d))
    price (fun a=>markedU a 0)=value w U ∧ price markRegime=value w U-k ∧
    (∀ m c e,0≤price (thresholdRow m c e)) ∧
    (∀ (c : Bool) (h : ℝ),0≤h → h≤2 → 0≤price (buyFeature false c h T)) ∧
    (value w U≤k → ∀ c,0≤price (saturationFeature c T)) ∧
    (k≤value w U → ∀ (c : Bool) (h : ℝ),0≤h → h≤2 → 0≤price (buyFeature true c h T)) := by
  intro U k price
  obtain ⟨inc,_,space⟩:=majority_room E S w hw tf (tp.trans_le bad)
  have evaluate (F : MarkedSix→ℝ):price F=average (sample w 6) (fun z=>F (markObservation E S U z)):=
    marked_feature_transfer E S U w key rep model F
  simp_rw [evaluate]
  obtain ⟨mass,regime⟩:=physical_mark_mass E S U inc w hw
  refine ⟨mass,regime,fun m c e=>physical_threshold E S w hw m c e,?_,?_,?_⟩
  · intro c h low high;exact actual_buy_rows E S U inc w hw false c h T bad xs space.le low high
  · intro low c;exact actual_sat_rows E S U inc w hw c T bad low space
  · intro room c h low high;exact actual_buy_rows E S U inc w hw true c h T bad xs room low high

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.physical_marked_rows
