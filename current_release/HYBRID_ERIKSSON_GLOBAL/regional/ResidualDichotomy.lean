import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace HybridResidual
open scoped BigOperators

/-- Integrating the residual gain on the same induced matching. Weights can
include any nonnegative root mark. Energies count each edge once. -/
theorem sum_matching {I : Type*} (roots : Finset I) (w C J : I → ℝ)
    (P b K k : ℝ) (hw : ∀ i ∈ roots, 0 ≤ w i)
    (hp : ∀ i ∈ roots, 0 ≤ P - C i - 4*b - 4*K*(2*k*J i-k^2)) :
    (∑ i ∈ roots, w i*C i) + 8*K*k*(∑ i ∈ roots, w i*J i) ≤
       (∑ i ∈ roots, w i)*(P-4*b+4*K*k^2) := by
  have term : ∀ i ∈ roots, w i*C i+(8*K*k)*(w i*J i)
      ≤ w i*(P-4*b+4*K*k^2) := by
    intro i hi
    have h := mul_nonneg (hw i hi) (hp i hi)
    nlinarith only [h]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum term

theorem choose_tangent {K c k : ℝ} (hK : 0 ≤ K) :
    K*(2*k*c-k^2) ≤ K*c^2 := by
  have h := mul_nonneg hK (sq_nonneg (c-k))
  nlinarith
theorem capped_tangent {K c k t : ℝ} (hK : 0 ≤ K) (hkt : k ≤ t) (htc : t ≤ c) :
    K*(2*k*c-k^2) ≤ K*(2*t*c-t^2) := by
  have h := mul_nonneg (mul_nonneg hK (sub_nonneg.mpr hkt))
    (show 0 ≤ (c-t)+(c-k) by linarith)
  nlinarith
end HybridResidual
#print axioms HybridResidual.sum_matching
#print axioms HybridResidual.capped_tangent
