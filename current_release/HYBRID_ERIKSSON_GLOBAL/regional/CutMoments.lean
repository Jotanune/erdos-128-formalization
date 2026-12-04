import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HybridCut
open scoped BigOperators

/-- The extra sample is independently weighted even if the other samples
    contain an induced pattern with internal edges. -/
theorem disjoint_event_factor {I J : Type*} (A : Finset I) (B : Finset J)
    (w : I → ℝ) (v : J → ℝ) :
    (∑ i ∈ A, ∑ j ∈ B, w i * v j) = (∑ i ∈ A, w i) * (∑ j ∈ B, v j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  exact (Finset.mul_sum B (fun j => v j) (w i)).symm

theorem interval_pattern {l x h f : ℝ} (hl : l ≤ x) (hh : x ≤ h) (hf : 0 ≤ f)
    (p q : ℕ) : 0 ≤ f * (x-l)^p * (h-x)^q :=
  mul_nonneg (mul_nonneg hf (pow_nonneg (sub_nonneg.mpr hl) p))
    (pow_nonneg (sub_nonneg.mpr hh) q)

theorem mixed_interval_pattern {I : Type*} (S : Finset I) (v f x : I → ℝ)
    (l h : ℝ) (p q : ℕ) (hv : ∀ i ∈ S, 0 ≤ v i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hl : ∀ i ∈ S, l ≤ x i) (hh : ∀ i ∈ S, x i ≤ h) :
    0 ≤ ∑ i ∈ S, v i * (f i * (x i - l)^p * (h - x i)^q) :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hv i hi)
    (interval_pattern (hl i hi) (hh i hi) (hf i hi) p q)

theorem two_events_exclude_common {a b s t : ℝ} (h : s*b ≠ t*a) :
    ¬ ∃ x : ℝ, s=x*a ∧ t=x*b := by
  rintro ⟨x, rfl, rfl⟩
  exact h (by ring)
end HybridCut

