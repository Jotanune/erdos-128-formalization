import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace HybridEriksson
open scoped BigOperators

private theorem exchange {I H : Type*} [Fintype I] [Fintype H]
    (c : I → ℝ) (p : H → ℝ) (M : I → H → ℝ) :
    (∑ i, c i * ∑ h, p h * M i h) = ∑ h, p h * ∑ i, c i * M i h := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- An exact nonnegative combination of lifted witnesses induces a separator in the projected variables. -/
theorem bridge_projection {I J H : Type*} [Fintype I] [Fintype J] [Fintype H]
    (w : H → ℝ) (a : J → ℝ) (y : I → ℝ) (g : J → H → ℝ) (T : I → H → ℝ)
    (hw : ∀ h, 0 ≤ w h) (ha : ∀ j, 0 ≤ a j)
    (physical : ∀ j, 0 ≤ ∑ h, w h * g j h)
    (columns : ∀ h, ∑ j, a j * g j h ≤ ∑ i, y i * T i h) :
    0 ≤ ∑ i, y i * ∑ h, w h * T i h := by
  calc
    0 ≤ ∑ j, a j * ∑ h, w h * g j h :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (ha j) (physical j))
    _ = ∑ h, w h * ∑ j, a j * g j h := exchange a w g
    _ ≤ ∑ h, w h * ∑ i, y i * T i h :=
      Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (columns h) (hw h))
    _ = ∑ i, y i * ∑ h, w h * T i h := (exchange y w T).symm

end HybridEriksson

#print axioms HybridEriksson.bridge_projection

