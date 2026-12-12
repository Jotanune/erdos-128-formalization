import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos128

/-- Scalar pure-profile expression. Its graph-theoretic premises are outside
this file and must not be inferred from this algebraic definition. -/
noncomputable def pureGuard (mu k : ℝ) : ℝ :=
  (mu - k) + (k + mu) ^ 2 / (1 + k) - 4 * mu ^ 2

theorem pureGuard_antitone_k (mu k₀ k₁ : ℝ) (hk₀ : 0 ≤ k₀) (hk : k₀ ≤ k₁) :
    pureGuard mu k₁ ≤ pureGuard mu k₀ := by
  have h₀ : 0 < 1 + k₀ := by linarith
  have h₁ : 0 < 1 + k₁ := by linarith
  have hid : pureGuard mu k₀ - pureGuard mu k₁ =
      (k₁ - k₀) * (1 - mu) ^ 2 / ((1 + k₀) * (1 + k₁)) := by
    unfold pureGuard
    field_simp [ne_of_gt h₀, ne_of_gt h₁]
    ring
  have hn : 0 ≤ (k₁ - k₀) * (1 - mu) ^ 2 /
      ((1 + k₀) * (1 + k₁)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg _))
      (mul_nonneg (le_of_lt h₀) (le_of_lt h₁))
  linarith

theorem pureGuard_mono_mu_at_floor (mu : ℝ) (hmu : mu ≤ (203 : ℝ) / 2000) :
    pureGuard mu (12 / 125) ≤ pureGuard (203 / 2000) (12 / 125) := by
  have hc : 0 ≤ (1 + 3 * (12 / 125 : ℝ)) -
      (3 + 4 * (12 / 125 : ℝ)) * ((203 : ℝ) / 2000 + mu) := by
    linarith
  have hn := mul_nonneg (sub_nonneg.mpr hmu) hc
  norm_num [pureGuard] at *
  nlinarith

/-- Kernel proof of the uniform *scalar* sign used in the independent low-cut
audit. This is not a proof that a given graph satisfies its scalar premises. -/
theorem pureGuard_negative (mu k : ℝ) (hmu : mu ≤ (203 : ℝ) / 2000)
    (hk : (12 : ℝ) / 125 ≤ k) : pureGuard mu k < 0 := by
  calc
    pureGuard mu k ≤ pureGuard mu (12 / 125) :=
      pureGuard_antitone_k mu (12 / 125) k (by norm_num) hk
    _ ≤ pureGuard (203 / 2000) (12 / 125) := pureGuard_mono_mu_at_floor mu hmu
    _ < 0 := by norm_num [pureGuard]

theorem pureGuard_reference_value :
    pureGuard (203 / 2000) (12 / 125) = (-65407 : ℝ) / 548000000 := by
  norm_num [pureGuard]

end Erdos128
