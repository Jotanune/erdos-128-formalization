import Main_SitePurchases
open scoped BigOperators

namespace AnchorRange239
variable {ι : Type*} [Fintype ι]

theorem share_bound (w z : ι → ℝ) (M : ℝ)
    (wn : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1) (up : ∀ i, z i ≤ M) :
    ∑ i, w i*z i ≤ M := by
  calc
    ∑ i, w i*z i ≤ ∑ i, w i*M :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (up i) (wn i))
    _ = M := by rw [← Finset.sum_mul, unit, one_mul]

theorem project_two_sides (m L U A B p q : ℝ) (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (low : L - m + p ≤ A) (high : m - U + q ≤ B) :
    L-A ≤ m ∧ m ≤ U+B := by constructor <;> linarith

theorem independent_four_blocks (w z : ι → ℝ) (L U : ℝ) (unit : ∑ i, w i = 1) :
    ∑ i, ∑ j, w i*w j*((z i-L)*(U-z j)) =
      ((∑ i, w i*z i)-L)*(U-(∑ i, w i*z i)) := by
  have hL : ∑ i, w i*(z i-L) = (∑ i, w i*z i)-L := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, unit, one_mul]
  have hU : ∑ i, w i*(U-z i) = U-(∑ i, w i*z i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, unit, one_mul]
  calc
    (∑ i, ∑ j, w i*w j*((z i-L)*(U-z j))) =
        ∑ i, ∑ j, (w i*(z i-L))*(w j*(U-z j)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = (∑ i, w i*(z i-L))*(∑ j, w j*(U-z j)) := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_mul]
    _ = _ := by rw [hL, hU]

theorem localizer_nonnegative (w z : ι → ℝ) (L U : ℝ) (unit : ∑ i, w i = 1)
    (lower : L ≤ ∑ i, w i*z i) (upper : ∑ i, w i*z i ≤ U) :
    0 ≤ ∑ i, ∑ j, w i*w j*((z i-L)*(U-z j)) := by
  rw [independent_four_blocks w z L U unit]
  exact mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr upper)

end AnchorRange239
#print axioms AnchorRange239.share_bound
#print axioms AnchorRange239.localizer_nonnegative
