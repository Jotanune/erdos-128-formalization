import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace HybridEriksson

/-- All edge densities here are directed. R is a fixed upper bound on rho - 8*b. -/
theorem regional_discriminant {R M b w l s : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hMR : M ≤ R) (hb : 0 ≤ b) (hw : 0 ≤ w) (hl : 0 < l) :
    0 ≤ M*s + (R/(R+2*b*w*l))*M/(4*l)*(s-l)^2 + 2*w*b*s^2 := by
  have hd : 0 < R+2*b*w*l := by positivity
  have he : 4*l*(R+2*b*w*l)*R *
      (M*s + (R/(R+2*b*w*l))*M/(4*l)*(s-l)^2 + 2*w*b*s^2) =
      M*((R+4*b*w*l)*s+R*l)^2 + 8*b*w*l*(R+2*b*w*l)*(R-M)*s^2 := by
    field_simp
    ring
  have h₁ : 0 ≤ R-M := sub_nonneg.mpr hMR
  have h₂ : 0 ≤ M*((R+4*b*w*l)*s+R*l)^2 + 8*b*w*l*(R+2*b*w*l)*(R-M)*s^2 := by positivity
  rw [← he] at h₂
  exact nonneg_of_mul_nonneg_right h₂ (by positivity)

/-- The strong negative-imbalance premise follows by adding the exact bipartite fill
with weight w+k*h and the ordinary complementary-half bound with weight 1-w-k*h. -/
theorem improved_negative_branch {R M b w k l h t C : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hMR : M ≤ R) (hb : 0 ≤ b) (hw : 0 ≤ w) (hk : 0 ≤ k) (hl : 0 < l)
    (hx : 0 ≤ h) (hx1 : h < 1)
    (hfill : 2*b*(w+k*h)*h^2*(1+h) ≤ (1-h)*(C+M*h/2))
    (hpoly : 0 ≤ t*R*(h+l)^2*(1-h)-4*l*R*h*(1-h)+8*l*b*(w+k*h)*h^2*(1+h)) :
    0 ≤ C+M/2*(-h+t/(2*l)*(-h-l)^2) := by
  have hr : 0 ≤ R-M := sub_nonneg.mpr hMR
  have hs : 0 ≤ (R-M)*(8*l*b*(w+k*h)*h^2*(1+h)) := by positivity
  have hp := mul_nonneg hM hpoly
  have hv : 0 ≤ R*(t*M*(h+l)^2*(1-h)-4*l*M*h*(1-h)+8*l*b*(w+k*h)*h^2*(1+h)) := by
    nlinarith only [hp,hs]
  have hy := nonneg_of_mul_nonneg_right hv hR
  have hh : 0 < 1-h := sub_pos.mpr hx1
  have extra := mul_le_mul_of_nonneg_left hfill (show 0 ≤ 4*l by positivity)
  have he : (4*l*(1-h))*(C+M/2*(-h+t/(2*l)*(-h-l)^2)) =
      (4*l)*((1-h)*(C+M*h/2)-2*b*(w+k*h)*h^2*(1+h)) +
      (t*M*(h+l)^2*(1-h)-4*l*M*h*(1-h)+8*l*b*(w+k*h)*h^2*(1+h)) := by
    field_simp
    ring
  have hh2 : 0 ≤ (4*l*(1-h))*(C+M/2*(-h+t/(2*l)*(-h-l)^2)) := by
    rw [he]; nlinarith only [hy,extra]
  exact nonneg_of_mul_nonneg_right hh2 (by positivity)

theorem improved_positive_branch {M l s t C : ℝ} (hM : 0 ≤ M) (hl : 0 < l)
    (ht : 0 ≤ t) (h : 0 ≤ C+M*s/2) :
    0 ≤ C+M/2*(s+t/(2*l)*(s-l)^2) := by
  have hp : 0 ≤ M/2*(t/(2*l))*(s-l)^2 := by positivity
  nlinarith only [hp,h]

/-- Use the entire negative-branch mixing weight and the untruncated bipartite fill. -/
theorem strong_fill_from_two_halves {h b w k rU rD rho : ℝ} (hh : h ≤ 1)
    (hw : 0 ≤ w+k*h) (hw1 : w+k*h ≤ 1)
    (hU : 2*b*(1+h) ≤ (1-h)*rU)
    (hD : 2*b*(1+h)^2 ≤ rD+h*rho) :
    2*b*(w+k*h)*h^2*(1+h) ≤ (1-h)*((1-w)*rD+w*rU-k*h*(rD-rU)
      -k*h^2*rho+(1/2-w)*h*rho-2*b*(1+h^2)+(rho-8*b)*h/2) := by
  have p := mul_nonneg hw (sub_nonneg.mpr hU)
  have q := mul_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hh)) (sub_nonneg.mpr hD)
  nlinarith only [p,q]

end HybridEriksson
#print axioms HybridEriksson.regional_discriminant
#print axioms HybridEriksson.improved_negative_branch
#print axioms HybridEriksson.improved_positive_branch


#print axioms HybridEriksson.strong_fill_from_two_halves
