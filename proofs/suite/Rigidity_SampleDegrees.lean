import Rigidity_SampleIndependence
open MeasureTheory Set Finset Filter R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

theorem row_cut_budget (μ : Measure ℝ) [IsProbabilityMeasure μ] {W U : ℝ×ℝ→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (um : Measurable U) (ub : ∀ p,U p∈Set.Icc 0 1)
    {δ : ℝ} (cut : rectBound μ (fun p=>W p-U p) δ) (A : Set ℝ) (am : MeasurableSet A) :
    (∫ x in A,degree μ W x ∂μ)-(∫ x in A,degree μ U x ∂μ)≤δ := by
  have cmp:=(abs_le.mp (cut A Set.univ am MeasurableSet.univ)).2
  rw [integral_sub (bounded_integrable _ wm wb) (bounded_integrable _ um ub)] at cmp
  change rectangleBill μ W A Set.univ-rectangleBill μ U A Set.univ≤δ at cmp
  simpa only [rectangle_rows μ wm wb,rectangle_rows μ um ub,Measure.restrict_univ] using cmp

theorem sample_light_sites {W : ℝ×ℝ→ℝ} (adm : AdmissibleKernel W) (regular : ∀ᵐ x ∂levelMeasure,degree levelMeasure W x=1/3)
    (g : WindowGraph) (p : ℝ→g.Sites) (mp : Measurable p) {δ h : ℝ} (cut : rectBound levelMeasure (fun t=>W t-g.step p t) δ) :
    let w:=partMass levelMeasure p
    ∀ T : Finset g.Sites,(∀ i∈T,row (matrixOf g.rel) w i≤1/3-h) → h*value w T≤δ := by
  intro w T bad
  let A:=p ⁻¹' (T : Set g.Sites)
  have am : MeasurableSet A:=mp T.finite_toSet.measurableSet
  have cmp:=row_cut_budget levelMeasure adm.meas adm.range (g.step_meas mp) (g.step_range _) cut A am
  have cell (i : g.Sites):MeasurableSet (block p i):=mp (measurableSet_singleton i)
  have rows:=(finite_model_moments levelMeasure p cell (matrixOf g.rel) (show g.step p=ᵐ[levelMeasure.prod levelMeasure] _ from .rfl)).1
  have rm : levelMeasure.real A=value w T:=label_mass levelMeasure p mp T
  have upper : (∫ x in A,degree levelMeasure (g.step p) x ∂levelMeasure)≤∫ _ in A,(1/3-h:ℝ) ∂levelMeasure:=by
    apply integral_mono_ae (bounded_integrable _ (measurable_degree _ (g.step_meas mp)) (degree_range levelMeasure (g.step_meas mp) (g.step_range _))) (integrable_const _)
    apply (ae_restrict_iff' am).mpr
    exact rows.mono fun x eq hx=>eq ▸ bad _ hx
  have costs : (∫ x in A,degree levelMeasure W x ∂levelMeasure)=∫ _ in A,(1/3:ℝ) ∂levelMeasure:=
    integral_congr_ae (ae_restrict_of_ae regular)
  rw [costs] at cmp
  simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,rm] at cmp upper
  linarith only [cmp,upper]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.row_cut_budget
#print axioms SparseHalfSuite.Graphon.sample_light_sites
