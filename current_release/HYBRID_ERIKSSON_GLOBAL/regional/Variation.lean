import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace HybridTV
open scoped BigOperators
/-- Finite dual bound for total variation, in the normalization TV = l1/2. -/
theorem oscillation {I : Type*} (S : Finset I) (c p q : I → ℝ) (L U : ℝ)
    (lo : ∀ i ∈ S, L ≤ c i) (hi : ∀ i ∈ S, c i ≤ U)
    (mass : ∑ i ∈ S, (q i - p i) = 0) :
    (∑ i ∈ S, c i*(q i-p i)) ≤ ((U-L)/2)*(∑ i ∈ S, |q i-p i|) := by
  let m := (L+U)/2
  have shift : (∑ i ∈ S, m*(q i-p i)) = 0 := by
    rw [← Finset.mul_sum, mass, mul_zero]
  have hev : (∑ i ∈ S, c i*(q i-p i)) =
      ∑ i ∈ S, (c i-m)*(q i-p i) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, shift, sub_zero]
  rw [hev, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i h
  have hb : |c i-m| ≤ (U-L)/2 := by
    rw [abs_le]
    constructor <;> dsimp [m] <;> linarith [lo i h, hi i h]
  calc
    (c i-m)*(q i-p i) ≤ |(c i-m)*(q i-p i)| := le_abs_self _
    _ = abs (c i-m) * abs (q i-p i) := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem negative_neighborhood {v s w t : ℝ} (hv : v<0)
    (h : w-v ≤ s*t) (margin : s*t ≤ -v/2) : w<0 := by linarith
end HybridTV
#print axioms HybridTV.oscillation
#print axioms HybridTV.negative_neighborhood
