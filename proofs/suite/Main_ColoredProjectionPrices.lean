import Main_ColoredAuxiliaryOrbits
import Main_ColoredProjectionLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
abbrev PlainType (n : ℕ):=(Fin n→Bool) × (Fin n→Fin n→Bool)
def trimType {n : ℕ} (a : PlainType (n+1)) : PlainType n:=
  (fun i=>a.1 i.castSucc,fun i j=>a.2 i.castSucc j.castSucc)

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Every payoff of the two lower-order unmarked types has its prescribed
projection from one and the same law on six-site types. -/
theorem smaller_type_payments (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (key : (Fin 6→I)→K) (rep : K→ColourSix) (model : ∀ u,∃ s,observation E S u=renameSix (rep (key u)) s)
    (f : PlainType 5→ℝ) (g : PlainType 4→ℝ) :
    let π:=typeMass (sample w 6) key
    average π (fun k=>featureMean (fun a=>f (trimType a)) (rep k))=average (sample w 5) (fun u=>f (observation E S u)) ∧
    average π (fun k=>featureMean (fun a=>g (trimType (trimType a))) (rep k))=average (sample w 4) (fun u=>g (observation E S u)) := by
  intro π
  constructor
  · rw [feature_transfer E S w key rep model]
    exact drop_last_draw w hw 5 (fun u=>f (observation E S u))
  · rw [feature_transfer E S w key rep model]
    exact (drop_last_draw w hw 5 (fun u=>g (observation E S (dropSite u)))).trans
      (drop_last_draw w hw 4 (fun u=>g (observation E S u)))

/-- The tables may bound a marked price by the maximum over its unmarked
fibre. No independence of the mark and the induced subgraph is required. -/
theorem joint_projection_bound (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (key : (Fin 6→I)→K) (rep : K→ColourSix) (model : ∀ u,∃ s,observation E S u=renameSix (rep (key u)) s)
    (f : PlainType 5→ℝ) (g : PlainType 4→ℝ) (v : V (Fin 5→I)) (z : V (Fin 4→I))
    (five : ∀ u,v u≤f (observation E S u)) (four : ∀ u,z u≤g (observation E S u)) :
    let π:=typeMass (sample w 6) key
    average (sample w 5) v+average (sample w 4) z≤average π (fun k=>
      featureMean (fun a=>f (trimType a)) (rep k)+featureMean (fun a=>g (trimType (trimType a))) (rep k)) := by
  intro π
  obtain ⟨eq5,eq4⟩:=smaller_type_payments E S w hw key rep model f g
  change _≤average π ((fun k=>featureMean (fun a=>f (trimType a)) (rep k))+
       (fun k=>featureMean (fun a=>g (trimType (trimType a))) (rep k)))
  rw [map_add,eq5,eq4]
  exact add_le_add (sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (five u) ((sample_law w hw 5).1 u)))
    (sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (four u) ((sample_law w hw 4).1 u)))
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.smaller_type_payments
#print axioms SparseHalfSuite.ColoredCuts.joint_projection_bound
