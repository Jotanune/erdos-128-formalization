import Rigidity_ThirdIndependence
import Rigidity_KernelMomentLimits
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem degree_below_independence (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (hm : Measurable W) (hw : ∀ p,W p∈Icc 0 1)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) : ∀ᵐ x ∂μ,degree μ W x≤kernelAlpha μ W := by
  filter_upwards [neighbours_stable μ hm hw ht] with x stable
  let S := neighbours W x
  have int : Integrable (fun y=>W (x,y)) μ := bounded_integrable μ (hm.comp measurable_prodMk_left) (fun y=>hw (x,y))
  have box y : W (x,y)≤S.indicator (fun _=>(1:ℝ)) y := by
    by_cases h : y∈S
    · simpa [h] using (hw (x,y)).2
    · exact (le_of_not_gt (show ¬0<W (x,y) from h)).trans_eq (by simp [h])
  have cmp := integral_mono int ((integrable_const (1:ℝ)).indicator stable.1) box
  rw [integral_indicator stable.1] at cmp
  exact (show degree μ W x≤μ.real S by simpa [degree,setIntegral_const] using cmp).trans (independent_le_alpha μ stable)

theorem relabel_stable (μ : Measure X) [IsFiniteMeasure μ] (e : X ≃ᵐ X) (pres : MeasurePreserving e μ μ)
    {W : X×X→ℝ} {S : Set X} (stable : stableSet μ W S) : stableSet μ (relabelKernel e W) (e ⁻¹' S) := by
  have ep : MeasurePreserving (e.prodCongr e) (μ.prod μ) (μ.prod μ) := pres.prod pres
  exact ⟨stable.1.preimage e.measurable,ep.quasiMeasurePreserving.ae stable.2⟩

theorem relabel_alpha (μ : Measure X) [IsProbabilityMeasure μ] (e : X ≃ᵐ X) (pres : MeasurePreserving e μ μ)
    {W : X×X→ℝ} (hm : Measurable W) : kernelAlpha μ (relabelKernel e W)=kernelAlpha μ W := by
  have lower (e : X ≃ᵐ X) (pres : MeasurePreserving e μ μ) (U : X×X→ℝ) (um : Measurable U) :
      kernelAlpha μ U≤kernelAlpha μ (relabelKernel e U) := by
    obtain ⟨S,ind,hS⟩ := independence_attained μ um
    have cap := independent_le_alpha μ (relabel_stable μ e pres ind)
    have m := pres.measure_preimage S.property.nullMeasurableSet
    rw [←hS];exact (congrArg ENNReal.toReal m).ge.trans cap
  have m : Measurable (relabelKernel e W) := hm.comp (e.prodCongr e).measurable
  have back := lower e.symm pres.symm (relabelKernel e W) m
  have id : relabelKernel e.symm (relabelKernel e W)=W := by funext p;simp [relabelKernel]
  rw [id] at back;exact back.antisymm (lower e pres W hm)

theorem relabel_admissible (e : ℝ ≃ᵐ ℝ) (pres : MeasurePreserving e levelMeasure levelMeasure)
    {W : ℝ×ℝ→ℝ} (hw : AdmissibleKernel W) : AdmissibleKernel (relabelKernel e W) := by
  let ep := e.prodCongr e
  have pp : MeasurePreserving ep (levelMeasure.prod levelMeasure) (levelMeasure.prod levelMeasure) := pres.prod pres
  have tp : MeasurePreserving (ep.prodCongr e) ((levelMeasure.prod levelMeasure).prod levelMeasure)
      ((levelMeasure.prod levelMeasure).prod levelMeasure) := pp.prod pres
  exact ⟨hw.meas.comp ep.measurable,fun p=>hw.range _,pp.quasiMeasurePreserving.ae hw.sym,
    (tp.integral_comp' (triangleTerm W)).trans hw.triangle⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.degree_below_independence
#print axioms SparseHalfSuite.Graphon.relabel_stable
#print axioms SparseHalfSuite.Graphon.relabel_alpha
#print axioms SparseHalfSuite.Graphon.relabel_admissible
