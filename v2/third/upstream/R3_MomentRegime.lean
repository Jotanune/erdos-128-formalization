import R3_Arcsine
open Real Finset
namespace R3Arcsine
theorem cubic_le_second {ι : Type*} [Fintype ι] (w : ι → ℝ) (X : ι → ι → ℝ)
    (w0 : ∀ i, 0≤w i) (box : ∀ i j, -1≤X i j ∧ X i j≤1) :
    (∑ i,∑ j,w i*w j*|X i j|^3)≤∑ i,∑ j,w i*w j*(X i j)^2 := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (w0 i) (w0 j))
  have b := abs_le.mpr (box i j)
  calc
    |X i j|^3 = |X i j|^2*|X i j| := by ring
    _ ≤ |X i j|^2*1 := mul_le_mul_of_nonneg_left b (sq_nonneg _)
    _ = _ := by simp

/-- Directly substitutable, sufficient regional assumptions using a Gram moment.
The input angle inequality is the centered_moment theorem. -/
theorem momentRegime (beta P q σ M : ℝ) (p0 : 0≤P) (p1 : P≤3197/20000)
    (q1 : q≤1/40) (m0 : 0≤M) (m1 : M≤1/50)
    (var : σ^2≤(1-2/π)*M)
    (rounding : 2*beta ≤ (1-439/500)*P+(439/500)*q/2+P*σ) :
    beta≤464617/20000000 ∧ beta<3/125 := by
  have piB : 1-2/π≤1/2 := by
    have := (le_div_iff₀ Real.pi_pos).mpr (show (1/2:ℝ)*π≤2 by linarith [Real.pi_le_four])
    linarith
  have sv := mul_le_mul_of_nonneg_right piB m0
  have s1 : σ≤1/10 := by nlinarith
  have best := mul_le_mul_of_nonneg_left s1 p0
  constructor <;> linarith
#print axioms cubic_le_second
#print axioms momentRegime
end R3Arcsine
