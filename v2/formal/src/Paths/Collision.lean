import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A denominator-free coincidence inequality. The weights and the mask
need not be normalised. The case of vanishing feature mass is included. -/
namespace L128.Paths
open Finset
noncomputable section

private theorem scale_one {t S p h D R b c : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ S)
    (hp : 0 ≤ p) (hd : p ≤ D^2) (hh : 0 ≤ h) (hh' : h ≤ 1) (hb : b+c ≤ 2*h*R) :
    t*S*p*(b+c) ≤ S^2*h*R^2 + (t*D)^2*p := by
  have h₁ := mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_nonneg ht hs) hp)
  have h₂ := mul_nonneg hh (sq_nonneg (S*R-t*p))
  have h₃ := mul_nonneg (mul_nonneg (sq_nonneg t) hp)
    (sub_nonneg.mpr (le_trans (mul_le_of_le_one_left hp hh') hd))
  linarith only [h₁,h₂,h₃]

variable {ι : Type*} [Fintype ι]

theorem collision (μ f b : ι → ℝ) (H R : ι → ι → ℝ) {t D : ℝ}
    (ht : 0 ≤ t) (hμ : ∀ i, 0 ≤ μ i) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ D)
    (hh : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1)
    (hb : ∀ i j, b i + b j ≤ 2 * H i j * R i j) :
    2*t*(∑ i, μ i*f i*b i) ≤
      (∑ i, μ i * ∑ j, μ j * H i j * R i j ^ 2) + (t*D)^2 := by
  let S := ∑ i, μ i*f i
  have hn : ∀ i, 0 ≤ μ i * f i := fun i => mul_nonneg (hμ i) (hf i).1
  have hs : 0 ≤ S := sum_nonneg (fun i _ => hn i)
  rcases hs.eq_or_lt with hz | hp
  · have z := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz.symm
    rw [sum_eq_zero (fun i hi => by rw [z i hi, zero_mul]), mul_zero]
    exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (hμ i)
      (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hμ j) (hh i j).1)
        (sq_nonneg _))) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  calc
    _ = ∑ i, ∑ j, μ i * μ j * (t*S*(f i * f j)*(b i + b j)) := by
      rw [show S^2 * (2*t*(∑ i, μ i*f i*b i)) =
          t*S*((∑ i, μ i*f i*b i)*S+S*(∑ i, μ i*f i*b i)) by ring]
      conv_lhs =>
        arg 2
        unfold S
        rw [sum_mul, sum_mul]
        simp only [mul_sum, ← sum_add_distrib]
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i, ∑ j, μ i * μ j * (S^2*H i j*R i j^2 + (t*D)^2*(f i*f j)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ i) (hμ j))
      have hd := le_trans (hf i).1 (hf i).2
      have h := mul_le_mul (hf i).2 (hf j).2 (hf j).1 hd
      exact scale_one ht hs (mul_nonneg (hf i).1 (hf j).1) (by rwa [sq])
        (hh i j).1 (hh i j).2 (hb i j)
    _ = _ := by
      conv_rhs =>
        rw [mul_add]
        arg 2
        rw [sq S]
        unfold S
        rw [sum_mul]
        simp only [mul_sum, sum_mul]
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

end
end L128.Paths
#print axioms L128.Paths.collision
