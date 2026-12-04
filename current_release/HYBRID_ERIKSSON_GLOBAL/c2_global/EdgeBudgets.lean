import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HybridEdgeBudgets
open scoped BigOperators

/-- Two complementary random halves with an oriented neighbourhood pair. -/
theorem oriented_offer {b s ar br er g : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (left : b ≤ s * ar + s^2 * er - g)
    (right : b ≤ (1-s) * br + (1-s)^2 * er - g) :
    b ≤ s*(1-s)*(ar+br+er)-g := by
  have p := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hs')
  have q := mul_le_mul_of_nonneg_left right hs
  nlinarith only [p,q]

/-- The imbalance term remains valid after clearing the denominator r² ≤ 1. -/
theorem variance_bound {b h r p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (bound : 4*b ≤ (1-h^2)*p) :
    4*b*(1+(h*r)^2) ≤ p := by
  have hh : 0 ≤ h^2 := sq_nonneg h
  have hp0 : 4*b ≤ p := by nlinarith [mul_nonneg hh hp]
  have x := mul_le_mul_of_nonneg_left hp0 hh
  have rr : 0 ≤ 1-r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1+r by linarith)]
  have y : 0 ≤ (4*b*h^2)*(1-r^2) := mul_nonneg (by positivity) rr
  nlinarith only [bound,x,y]

/-- Randomly flip the whole residual optimal bipartition. -/
theorem cut_residual {i iR p c e r : ℝ}
    (cut : i ≤ iR + (p-c-e)/2) (bcl : iR ≤ 2/47*r^2) :
    0 ≤ p-c-e+4/47*r^2-2*i := by linarith

theorem affine_hedge {b p c e m n r : ℝ}
    (budget : 4*b ≤ p-c-(m*e-n*r^2)) :
    0 ≤ p-c-m*e+n*r^2-4*b := by linarith

theorem rooted_square {ι : Type*} (s : Finset ι) (w v f : ι → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hv : ∀ a ∈ s, 0 ≤ v a) :
    0 ≤ ∑ a ∈ s, w a*v a*(f a)^2 :=
  Finset.sum_nonneg fun a ha => mul_nonneg (mul_nonneg (hw a ha) (hv a ha)) (sq_nonneg _)

end HybridEdgeBudgets
#print axioms HybridEdgeBudgets.oriented_offer
#print axioms HybridEdgeBudgets.variance_bound
#print axioms HybridEdgeBudgets.cut_residual
#print axioms HybridEdgeBudgets.rooted_square
