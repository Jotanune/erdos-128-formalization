import Erdos128.Definitions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V B : Type*} [Fintype V] [Fintype B]

/-- Finite Gram data; the weights need not have total mass one. -/
def gramKernel (p : B → ℝ) (g : B → V → ℝ) (u v : V) : ℝ :=
  ∑ b, p b * g b u * g b v

/-- Squared norm on ordered pairs, with both site weights. -/
def kernelNormSq (nu : V → ℝ) (K : V → V → ℝ) : ℝ :=
  ∑ u, ∑ v, nu u * nu v * (K u v) ^ 2

def kernelPairing (nu : V → ℝ) (A K : V → V → ℝ) : ℝ :=
  ∑ u, ∑ v, nu u * nu v * A u v * K u v

def oppositeKernel (side : V → Bool) (K : V → V → ℝ) (u v : V) : ℝ :=
  if side u = side v then 0 else K u v

def sideSign (side : V → Bool) (v : V) : ℝ := if side v then 1 else -1

/-- Exact finite rearrangement; no sign or probability hypothesis is needed. -/
theorem gram_square_sos (p : B → ℝ) (g : B → V → ℝ) (a : V → ℝ) :
    (∑ u, ∑ v, a u * a v * (gramKernel p g u v) ^ 2) =
      ∑ b, ∑ c, p b * p c * (∑ v, a v * g b v * g c v) ^ 2 := by
  have hexpand (u v : V) :
      a u * a v * (gramKernel p g u v) ^ 2 =
        ∑ b, ∑ c, p b * p c *
          (a u * g b u * g c u) * (a v * g b v * g c v) := by
    simp only [gramKernel, pow_two, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  simp only [hexpand]
  calc
    (∑ u, ∑ v, ∑ b, ∑ c, p b * p c *
      (a u * g b u * g c u) * (a v * g b v * g c v)) =
        ∑ u, ∑ b, ∑ v, ∑ c, p b * p c *
          (a u * g b u * g c u) * (a v * g b v * g c v) := by
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.sum_comm]
    _ = ∑ b, ∑ u, ∑ v, ∑ c, p b * p c *
          (a u * g b u * g c u) * (a v * g b v * g c v) := by
            rw [Finset.sum_comm]
    _ = ∑ b, ∑ u, ∑ c, ∑ v, p b * p c *
          (a u * g b u * g c u) * (a v * g b v * g c v) := by
            apply Finset.sum_congr rfl
            intro b _
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.sum_comm]
    _ = ∑ b, ∑ c, ∑ u, ∑ v, p b * p c *
          (a u * g b u * g c u) * (a v * g b v * g c v) := by
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.sum_comm]
    _ = ∑ b, ∑ c, p b * p c * (∑ v, a v * g b v * g c v) ^ 2 := by
            apply Finset.sum_congr rfl
            intro b _
            apply Finset.sum_congr rfl
            intro c _
            simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u _
            apply Finset.sum_congr rfl
            intro v _
            ring

theorem gram_signed_square_nonneg (p : B → ℝ) (hp : ∀ b, 0 ≤ p b)
    (g : B → V → ℝ) (a : V → ℝ) :
    0 ≤ ∑ u, ∑ v, a u * a v * (gramKernel p g u v) ^ 2 := by
  rw [gram_square_sos]
  exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (hp b) (hp c)) (sq_nonneg _)

theorem signed_square_eq_total_sub_cross (nu : V → ℝ) (side : V → Bool)
    (K : V → V → ℝ) :
    (∑ u, ∑ v, (nu u * sideSign side u) * (nu v * sideSign side v) * (K u v) ^ 2) =
      kernelNormSq nu K - 2 * kernelNormSq nu (oppositeKernel side K) := by
  have hpoint (u v : V) :
      (nu u * sideSign side u) * (nu v * sideSign side v) * (K u v) ^ 2 =
        nu u * nu v * (K u v) ^ 2 -
          2 * (nu u * nu v * (oppositeKernel side K u v) ^ 2) := by
    cases hu : side u <;> cases hv : side v <;>
      simp [sideSign, oppositeKernel, hu, hv] <;> ring
  simp only [hpoint, kernelNormSq, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The factor two follows from a proved Gram sum of squares. -/
theorem gram_cross_norm_bound (nu : V → ℝ) (side : V → Bool)
    (p : B → ℝ) (hp : ∀ b, 0 ≤ p b) (g : B → V → ℝ) :
    2 * kernelNormSq nu (oppositeKernel side (gramKernel p g)) ≤
      kernelNormSq nu (gramKernel p g) := by
  have hs := gram_signed_square_nonneg p hp g (fun v => nu v * sideSign side v)
  rw [signed_square_eq_total_sub_cross] at hs
  linarith

theorem kernelNormSq_nonneg (nu : V → ℝ) (hnu : ∀ v, 0 ≤ nu v)
    (K : V → V → ℝ) : 0 ≤ kernelNormSq nu K :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (hnu u) (hnu v)) (sq_nonneg _)

/-- Algebraic weighted Cauchy, including zero site weights. -/
theorem kernelPairing_sq_le (nu : V → ℝ) (hnu : ∀ v, 0 ≤ nu v)
    (A K : V → V → ℝ) :
    (kernelPairing nu A K) ^ 2 ≤ kernelNormSq nu A * kernelNormSq nu K := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    (s := (Finset.univ : Finset V) ×ˢ Finset.univ)
    (r := fun z => nu z.1 * nu z.2 * A z.1 z.2 * K z.1 z.2)
    (f := fun z => nu z.1 * nu z.2 * (A z.1 z.2) ^ 2)
    (g := fun z => nu z.1 * nu z.2 * (K z.1 z.2) ^ 2)
    (fun z _ => mul_nonneg (mul_nonneg (hnu z.1) (hnu z.2)) (sq_nonneg _))
    (fun z _ => mul_nonneg (mul_nonneg (hnu z.1) (hnu z.2)) (sq_nonneg _))
    (fun z _ => by ring)
  simpa only [kernelPairing, kernelNormSq, Finset.sum_product] using hc

theorem kernelPairing_opposite (nu : V → ℝ) (side : V → Bool)
    (A K : V → V → ℝ) (hsupport : ∀ u v, side u = side v → A u v = 0) :
    kernelPairing nu A K = kernelPairing nu A (oppositeKernel side K) := by
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases hside : side u = side v
  · simp [oppositeKernel, hside, hsupport u v hside]
  · simp [oppositeKernel, hside]

/-- Finite weighted Gram factor two, on ordered pairs. A need not be symmetric. -/
theorem finite_gram_factor_two (nu : V → ℝ) (hnu : ∀ v, 0 ≤ nu v)
    (side : V → Bool) (p : B → ℝ) (hp : ∀ b, 0 ≤ p b) (g : B → V → ℝ)
    (A : V → V → ℝ) (hsupport : ∀ u v, side u = side v → A u v = 0) :
    (kernelPairing nu A (gramKernel p g)) ^ 2 ≤
      kernelNormSq nu A * kernelNormSq nu (gramKernel p g) / 2 := by
  rw [kernelPairing_opposite nu side A (gramKernel p g) hsupport]
  have hc := kernelPairing_sq_le nu hnu A (oppositeKernel side (gramKernel p g))
  have hg := mul_le_mul_of_nonneg_left (gram_cross_norm_bound nu side p hp g)
    (kernelNormSq_nonneg nu hnu A)
  nlinarith

end Erdos128
