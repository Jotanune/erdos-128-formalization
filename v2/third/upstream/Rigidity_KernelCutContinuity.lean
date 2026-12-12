import Rigidity_KernelLayers
import Rigidity_KernelMonotone

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem bounded_version (μ : Measure X) {f : X → ℝ} (hf : f ∈ physical μ) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc 0 1) ∧ f =ᵐ[μ] g := by
  let k := hf.1.1.mk f
  refine ⟨fun x => max 0 (min 1 (k x)), measurable_const.max (measurable_const.min hf.1.1.measurable_mk),
    fun _ => ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩, ?_⟩
  filter_upwards [hf.1.1.ae_eq_mk, hf.2.1] with x eq bounds
  rw [← show f x = k x from eq, min_eq_right bounds.2,max_eq_right bounds.1]

theorem test_congr (μ : Measure X) (W : X × X → ℝ) {f g : X → ℝ} (eq : f =ᵐ[μ] g) :
    kernelEnergy μ W f = kernelEnergy μ W g := by
  unfold kernelEnergy
  apply congrArg (· / 2)
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae eq,Measure.quasiMeasurePreserving_snd.ae eq] with p h₁ h₂
  rw [show f p.1 = g p.1 from h₁, show f p.2 = g p.2 from h₂]

theorem layer_bound (μ : Measure X) [IsFiniteMeasure μ] {F : X × X → ℝ} (int : Integrable F (μ.prod μ))
    {f g : X → ℝ} (mf : Measurable f) (mg : Measurable g) (bf : ∀ x, f x ∈ Icc 0 1) (bg : ∀ x, g x ∈ Icc 0 1)
    {δ : ℝ} (cut : rectBound μ F δ) :
    |∫ p, F p * (f p.1*g p.2) ∂(μ.prod μ)| ≤ δ := by
  rw [layer_formula μ int mf mg bf bg]
  have h (u : ℝ × ℝ) := cut _ _ (measurable_levelSet mf u.1) (measurable_levelSet mg u.2)
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ := levelMeasure.prod levelMeasure) (Eventually.of_forall fun u => (Real.norm_eq_abs _).trans_le (h u))

theorem test_cut_bound (μ : Measure X) [IsFiniteMeasure μ] {U W : X × X → ℝ}
    (mu : Measurable U) (mw : Measurable W) (bu : ∀ p, U p ∈ Icc 0 1) (bw : ∀ p, W p ∈ Icc 0 1)
    {δ : ℝ} (cut : rectBound μ (fun p => W p-U p) δ) {f : X → ℝ} (hf : f ∈ physical μ) :
    |kernelEnergy μ W f - kernelEnergy μ U f| ≤ δ/2 := by
  obtain ⟨g,mg,bg,eq⟩ := bounded_version μ hf
  rw [test_congr μ W eq,test_congr μ U eq]
  have ig := hf.1.congr eq
  have int {K : X × X → ℝ} (mk : Measurable K) (bk : ∀ p, K p ∈ Icc 0 1) : Integrable K (μ.prod μ) :=
    (integrable_const (1:ℝ)).mono' mk.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bk p).1]; exact (bk p).2)
  have bd := layer_bound μ ((int mw bw).sub (int mu bu)) mg mg bg bg cut
  simp only [Pi.sub_apply,sub_mul,integral_sub (integrable_energy μ mw bw ig) (integrable_energy μ mu bu ig)] at bd
  unfold kernelEnergy
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right bd (by norm_num)

theorem beta_cut_bound (μ : Measure X) [IsProbabilityMeasure μ] {U W : X × X → ℝ}
    (mu : Measurable U) (mw : Measurable W) (bu : ∀ p, U p ∈ Icc 0 1) (bw : ∀ p, W p ∈ Icc 0 1)
    {δ : ℝ} (cut : rectBound μ (fun p => W p-U p) δ) :
    |kernelBeta μ W - kernelBeta μ U| ≤ δ/2 := by
  have half : (fun _ : X => (1/2 : ℝ)) ∈ physical μ :=
    ⟨integrable_const _, Eventually.of_forall (fun _ => by constructor <;> norm_num), by simp⟩
  have one : kernelBeta μ W - δ/2 ≤ kernelBeta μ U := by
    apply le_csInf (s := kernelEnergy μ U '' physical μ) ⟨_,⟨_,half,rfl⟩⟩
    rintro _ ⟨f,hf,rfl⟩
    linarith [(abs_le.mp (test_cut_bound μ mu mw bu bw cut hf)).2,beta_le_test μ (fun p => (bw p).1) hf]
  have two : kernelBeta μ U - δ/2 ≤ kernelBeta μ W := by
    apply le_csInf (s := kernelEnergy μ W '' physical μ) ⟨_,⟨_,half,rfl⟩⟩
    rintro _ ⟨f,hf,rfl⟩
    linarith [(abs_le.mp (test_cut_bound μ mu mw bu bw cut hf)).1,beta_le_test μ (fun p => (bu p).1) hf]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.bounded_version
#print axioms SparseHalfSuite.Graphon.test_congr
#print axioms SparseHalfSuite.Graphon.layer_bound
#print axioms SparseHalfSuite.Graphon.test_cut_bound
#print axioms SparseHalfSuite.Graphon.beta_cut_bound

