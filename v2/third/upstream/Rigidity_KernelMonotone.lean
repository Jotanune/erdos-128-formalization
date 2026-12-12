import Rigidity_KernelModels
import Rigidity_TriangleKernel

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem integrable_energy (μ : Measure X) {W : X × X → ℝ} (hm : Measurable W)
    (bounds : ∀ p, W p ∈ Icc 0 1) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun p : X × X => W p * (f p.1*f p.2)) (μ.prod μ) :=
  (hf.mul_prod hf).bdd_mul hm.aestronglyMeasurable
    ⟨1,fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (bounds p).1]; exact (bounds p).2⟩

theorem product_nonnegative (μ : Measure X) {f : X → ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∀ᵐ p ∂(μ.prod μ), 0 ≤ f p.1 * f p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf, Measure.quasiMeasurePreserving_snd.ae hf]
    with p h₁ h₂
  exact mul_nonneg h₁ h₂

theorem energy_nonnegative (μ : Measure X) {W : X × X → ℝ} (hw : ∀ p, 0 ≤ W p)
    {f : X → ℝ} (hf : f ∈ physical μ) : 0 ≤ kernelEnergy μ W f := by
  apply div_nonneg _ (by norm_num)
  exact integral_nonneg_of_ae ((product_nonnegative μ (hf.2.1.mono fun _ h => h.1)).mono
    fun p h => mul_nonneg (hw p) h)

theorem beta_le_test (μ : Measure X) {W : X × X → ℝ} (hw : ∀ p, 0 ≤ W p)
    {f : X → ℝ} (hf : f ∈ physical μ) : kernelBeta μ W ≤ kernelEnergy μ W f := by
  change sInf (kernelEnergy μ W '' physical μ) ≤ _
  apply csInf_le (s := kernelEnergy μ W '' physical μ) _ ⟨f,hf,rfl⟩
  exact ⟨0,fun _ ⟨g,hg,e⟩ => e ▸ energy_nonnegative μ hw hg⟩

theorem energy_order (μ : Measure X) {U W : X × X → ℝ} (mu : Measurable U) (mw : Measurable W)
    (bu : ∀ p, U p ∈ Icc 0 1) (bw : ∀ p, W p ∈ Icc 0 1) (order : U ≤ᵐ[μ.prod μ] W)
    {f : X → ℝ} (hf : f ∈ physical μ) : kernelEnergy μ U f ≤ kernelEnergy μ W f := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply integral_mono_ae (integrable_energy μ mu bu hf.1) (integrable_energy μ mw bw hf.1)
  filter_upwards [order,product_nonnegative μ (hf.2.1.mono fun _ h => h.1)] with p h n
  exact mul_le_mul_of_nonneg_right h n

theorem beta_order (μ : Measure X) [IsProbabilityMeasure μ] {U W : X × X → ℝ}
    (mu : Measurable U) (mw : Measurable W) (bu : ∀ p, U p ∈ Icc 0 1)
    (bw : ∀ p, W p ∈ Icc 0 1) (order : U ≤ᵐ[μ.prod μ] W) : kernelBeta μ U ≤ kernelBeta μ W := by
  have half : (fun _ : X => (1/2 : ℝ)) ∈ physical μ :=
    ⟨integrable_const _, Eventually.of_forall (fun _ => by constructor <;> norm_num), by simp⟩
  change _ ≤ sInf (kernelEnergy μ W '' physical μ)
  apply le_csInf (s := kernelEnergy μ W '' physical μ) ⟨_,⟨_,half,rfl⟩⟩
  rintro _ ⟨f,hf,rfl⟩
  exact (beta_le_test μ (fun p => (bu p).1) hf).trans (energy_order μ mu mw bu bw order hf)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.integrable_energy
#print axioms SparseHalfSuite.Graphon.product_nonnegative
#print axioms SparseHalfSuite.Graphon.energy_nonnegative
#print axioms SparseHalfSuite.Graphon.beta_le_test
#print axioms SparseHalfSuite.Graphon.energy_order
#print axioms SparseHalfSuite.Graphon.beta_order

