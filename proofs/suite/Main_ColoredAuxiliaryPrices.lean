import Main_ColoredAuxiliaryOrbits
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Minimum Cuts PentagonGluing
noncomputable section
/-- Use a prescribed extension assignment, so that forgetting the mark
uses exactly the ownership relation checked in the projection matrix. -/
theorem auxiliary_prices {I K:Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (E:I→I→Prop) [DecidableRel E] (S H:Finset I) (w:V I) {n:Nat}
    (rep:K→AuxMask n) (key:(Fin n→I)→K)
    (model:∀ u,∃ p:Equiv.Perm (Fin n),auxObservation E S H u=auxPull (rep (key u)) p) (f:AuxMask n→ℝ):
    average (typeMass (sample w n) key) (fun k=>auxMean f (rep k))=
    average (sample w n) (fun u=>f (auxObservation E S H u)):=by
  rw [type_integral,←expectation_symmetrize w (fun u=>f (auxObservation E S H u))]
  change (∑ u,sample w n u * _)=∑ u,sample w n u * _
  apply sum_congr rfl
  intro u _
  obtain ⟨p,h⟩:=model u
  have orig:auxMean f (auxObservation E S H u)=symmetrize (fun v=>f (auxObservation E S H v)) u:=rfl
  rw [←orig,h]
  apply congrArg (fun z=>sample w n u*z)
  exact (symmetrize_invariant (fun v=>f (auxPull (rep (key u)) v)) p id).symm

theorem folded_extension {I J R:Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype R]
    (E:I→I→Prop) [DecidableRel E] (S H:Finset I) (w:V I) (hw:capacities w) {n:Nat}
    (rep:J→AuxMask n) (key:(Fin n→I)→J)
    (model:∀ u,∃ p:Equiv.Perm (Fin n),auxObservation E S H u=auxPull (rep (key u)) p)
    (price:R→AuxMask n→ℝ) (mult:R→ℝ) (non:∀ j,0≤mult j)
    (valid:∀ j,0≤average (sample w n) (fun u=>price j (auxObservation E S H u)))
    (cap:J→ℝ) (fibre:∀ k,(∑ j,mult j*auxMean (price j) (rep k))≤cap k):
    0≤average (sample w n) (fun u=>cap (key u)):=by
  let μ:=typeMass (sample w n) key
  have pr:capacities μ:=type_law _ (sample_law w hw n) _
  have ge (j:R):0≤average μ (fun k=>auxMean (price j) (rep k)):=by
    rw [auxiliary_prices E S H w rep key model]
    exact valid j
  have pay:0≤average μ (fun k=>∑ j,mult j*auxMean (price j) (rep k)):=by
    simp_rw [avg_sum,avg_scale]
    exact sum_nonneg (fun j _=>mul_nonneg (non j) (ge j))
  rw [←type_integral (sample w n) key]
  exact pay.trans (sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (fibre k) (pr.1 k)))
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.auxiliary_prices
#print axioms SparseHalfSuite.ColoredCuts.folded_extension
