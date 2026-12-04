import Rigidity_KernelMantel
import Rigidity_KernelClassification

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def rectangleBill (μ : Measure X) (W : X × X → ℝ) (s t : Set X) :=
  ∫ p in s ×ˢ t, W p ∂(μ.prod μ)

theorem rectangle_reverse (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (sym : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap) (s t : Set X) :
    rectangleBill μ W t s = rectangleBill μ W s t := by
  unfold rectangleBill
  rw [←setIntegral_prod_swap (μ := μ) (ν := μ) s t W]
  exact integral_congr_ae (ae_restrict_of_ae sym)

theorem rectangle_rows (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (s t : Set X) :
    rectangleBill μ W s t = ∫ x in s, degree (μ.restrict t) W x ∂μ := by
  unfold rectangleBill degree
  rw [←Measure.prod_restrict]
  exact integral_prod _ (bounded_integrable _ hm hw)

theorem rectangle_cap (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (s t : Set X) :
    rectangleBill μ W s t ≤ μ.real s * μ.real t := by
  have cmp := integral_mono (bounded_integrable ((μ.prod μ).restrict (s ×ˢ t)) hm hw)
    (integrable_const (1:ℝ)) (fun p => (hw p).2)
  simpa [rectangleBill,measureReal_restrict_apply_univ,measureReal_prod_prod] using cmp

theorem rectangle_independent (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    {s : Set X} (ind : stableSet μ W s) : rectangleBill μ W s s = 0 := by
  have z : W =ᵐ[(μ.prod μ).restrict (s ×ˢ s)] 0 :=
    (ae_restrict_iff' (ind.1.prod ind.1)).mpr (ind.2.mono fun _ h b => h b.1 b.2)
  change (∫ p, W p ∂(μ.prod μ).restrict (s ×ˢ s)) = _
  exact (integral_congr_ae z).trans (integral_zero ..)

theorem rectangle_mantel (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (sym : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0) (s : Set X) :
    rectangleBill μ W s s / 2 ≤ (μ.real s)^2/4 := by
  let ν := μ.restrict s
  have eq : ν.prod ν = (μ.prod μ).restrict (s ×ˢ s) := Measure.prod_restrict _ _
  have tri : (ν.prod ν).prod ν = ((μ.prod μ).prod μ).restrict ((s ×ˢ s) ×ˢ s) := by
    rw [eq];exact Measure.prod_restrict _ _
  have sy : ∀ᵐ p ∂(ν.prod ν), W p = W p.swap := eq ▸ ae_restrict_of_ae sym
  have nn (p : (X × X) × X) : 0 ≤ triangleTerm W p := mul_nonneg (mul_nonneg (hw _).1 (hw _).1) (hw _).1
  have zero := (integral_eq_zero_iff_of_nonneg nn (triangle_integrable μ hm hw)).mp ht
  have z : triangleTerm W =ᵐ[(ν.prod ν).prod ν] 0 := tri ▸ ae_restrict_of_ae zero
  have t := weighted_mantel ν hm hw sy ((integral_congr_ae z).trans (integral_zero ..))
  simpa [rectangleBill,eq,ν,measureReal_restrict_apply_univ] using t

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.rectangle_reverse
#print axioms SparseHalfSuite.Graphon.rectangle_rows
#print axioms SparseHalfSuite.Graphon.rectangle_cap
#print axioms SparseHalfSuite.Graphon.rectangle_independent
#print axioms SparseHalfSuite.Graphon.rectangle_mantel

