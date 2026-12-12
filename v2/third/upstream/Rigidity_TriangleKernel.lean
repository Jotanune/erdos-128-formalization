import Rigidity_Fubini

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
variable {X : Type*} [MeasurableSpace X]

/-- Homomorphism integrand with the undirected edge represented by a symmetric kernel. -/
def triangleTerm (W : X × X → ℝ) (p : (X × X) × X) : ℝ :=
  W p.1 * W (p.1.1,p.2) * W (p.1.2,p.2)

theorem triangle_integrable (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) :
    Integrable (triangleTerm W) ((μ.prod μ).prod μ) := by
  apply (integrable_const (1 : ℝ)).mono'
  · unfold triangleTerm
    exact ((hm.comp measurable_fst).mul (hm.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) |>.mul
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro p
    have h₁ := hw p.1
    have h₂ := hw (p.1.1,p.2)
    have h₃ := hw (p.1.2,p.2)
    unfold triangleTerm
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h₁.1 h₂.1) h₃.1)]
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₁.2 h₂.1).trans
      (by simpa using h₂.2)) h₃.1).trans (by simpa using h₃.2)

/-- A positive edge has essentially disjoint neighborhood sections, on the full product. -/
theorem disjoint_neighbors (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0) :
    ∀ᵐ p ∂(μ.prod μ), 0 < W p → ∀ᵐ z ∂μ, ¬ (0 < W (p.1,z) ∧ 0 < W (p.2,z)) := by
  have nn (p : (X × X) × X) : 0 ≤ triangleTerm W p :=
    mul_nonneg (mul_nonneg (hw _).1 (hw _).1) (hw _).1
  have h := (zero_sections (triangle_integrable μ hm hw) nn).mp ht
  filter_upwards [h] with p hp
  intro edge
  filter_upwards [hp] with z hz
  intro both
  exact (ne_of_gt (mul_pos (mul_pos edge both.1) both.2)) hz

end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.triangle_integrable
#print axioms SparseHalfSuite.Graphon.disjoint_neighbors

