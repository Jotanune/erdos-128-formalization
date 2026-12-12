import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
namespace SparseHalfSuite.Graphon
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The nonnegative integrand may be tested section by section without selecting a point. -/
theorem zero_sections {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν))
    (nonneg : ∀ p, 0 ≤ f p) :
    (∫ p, f p ∂(μ.prod ν)) = 0 ↔ ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x,y) = 0 := by
  constructor
  · intro h
    exact Measure.ae_ae_of_ae_prod ((integral_eq_zero_iff_of_nonneg nonneg hf).mp h)
  · intro h
    rw [integral_prod f hf]
    calc
      _ = ∫ _, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [h] with x hx
        calc
          _ = ∫ _, (0 : ℝ) ∂ν := integral_congr_ae hx
          _ = _ := integral_zero ..
      _ = 0 := integral_zero ..

end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.zero_sections

