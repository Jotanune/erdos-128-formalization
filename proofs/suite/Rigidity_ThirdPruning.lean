import Rigidity_KernelReserveTransfer
import Rigidity_KernelHighRegion
import Rigidity_WindowErase

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem independent_square_price (μ : Measure X) [IsProbabilityMeasure μ] {U W : X×X→ℝ}
    (um : Measurable U) (ub : ∀ p,U p∈Icc 0 1) (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    {δ : ℝ} (cut : rectBound μ (fun p=>U p-W p) δ) {S : Set X} (stable : stableSet μ W S) :
    rectangleBill μ U S S≤δ := by
  have b := cut S S stable.1 stable.1
  have zero := rectangle_independent μ stable
  unfold rectangleBill at zero ⊢
  rw [integral_sub (bounded_integrable (μ.prod μ) um ub).integrableOn
    (bounded_integrable (μ.prod μ) wm wb).integrableOn,zero,sub_zero] at b
  exact (le_abs_self _).trans b

/-- Inside S, an edge cannot join two rows having more than half of the
complement as neighbours. Charge the remaining mass to the integral on S². -/
theorem prune_square (μ : Measure X) [IsProbabilityMeasure μ] {U : X×X→ℝ}
    (um : Measurable U) (ub : ∀ p,U p∈Icc 0 1)
    (triangle : ∫ p,triangleTerm U p ∂((μ.prod μ).prod μ)=0) {e : ℝ}
    (floor : ∀ᵐ x ∂μ,1/3-e≤degree μ U x) (alpha : kernelAlpha μ U≤1/3+e)
    (S : Set X) (ms : MeasurableSet S) (large : 2*e≤μ.real S-1/3) :
    ((μ.real S-1/3)/2-e)*(μ.real S-1/3-e)≤rectangleBill μ U S S := by
  let d := degree (μ.restrict S) U
  let outside := degree (μ.restrict Sᶜ) U
  let H := {x | μ.real Sᶜ/2<outside x}
  have stable := upper_degree_stable μ um ub triangle Sᶜ
  change stableSet μ U H at stable
  have small := (independent_le_alpha μ stable).trans alpha
  let L := S\H
  have ml : MeasurableSet L := ms.diff stable.1
  let h := (μ.real S-1/3)/2-e
  have h0 : 0≤h := by dsimp [h];linarith
  have decomposition (x : X) : degree μ U x=d x+outside x := by
    have parts := degree_union μ um ub (disjoint_compl_right (a:=S)) ms.compl x
    simpa [d,outside] using parts
  have rem : μ.real S+μ.real Sᶜ=1 := by simpa using measureReal_add_measureReal_compl (μ:=μ) ms
  have point : ∀ᵐ x ∂μ.restrict L, h≤d x := by
    filter_upwards [ae_restrict_of_ae floor,ae_restrict_mem ml] with x lower good
    have off : outside x≤μ.real Sᶜ/2 := le_of_not_gt good.2
    dsimp [h];linarith only [off,lower,decomposition x,rem]
  have meas := measurable_degree (μ.restrict S) um
  have int : Integrable d μ := bounded_integrable μ meas (degree_range (μ.restrict S) um ub)
  have bill := integral_mono_ae (integrable_const h) int.integrableOn point
  have low : h*μ.real L≤∫ x in L,d x ∂μ := by simpa [setIntegral_const,mul_comm] using bill
  have grow : (∫ x in L,d x ∂μ)≤∫ x in S,d x ∂μ :=
    integral_mono_measure (Measure.restrict_mono_set μ diff_subset)
      (Eventually.of_forall fun x=>(degree_range (μ.restrict S) um ub x).1) int.integrableOn
  have size := measureReal_diff_add_inter (μ:=μ) (s:=S) stable.1
  have keep := measureReal_mono (μ:=μ) (inter_subset_right : S∩H⊆H)
  have l : μ.real S-1/3-e≤μ.real L := by dsimp [L];linarith only [size,keep,small]
  rw [rectangle_rows μ um ub]
  exact ((mul_le_mul_of_nonneg_left l h0).trans low).trans grow

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.independent_square_price
#print axioms SparseHalfSuite.Graphon.prune_square
