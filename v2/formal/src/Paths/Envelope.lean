import Paths.Collision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact scalar part of the strong-path inequality and of the
quadrilateral bound. No interval arithmetic is needed. -/
namespace L128.Paths
noncomputable section

def A (t : ℝ) := t^2+3*t+1
def Bden (t : ℝ) := t*(t+3)^2
def curve (t : ℝ) := (Bden t-2*A t)*(t+1)/(A t*Bden t)
def top : ℝ := 15811580413566/10^14
def point : ℝ := 142398936/10^8
def gap (t : ℝ) := top*(A t*Bden t) - (Bden t-2*A t)*(t+1)
def slope : ℝ :=
  top*(5*point^4+36*point^3+84*point^2+66*point+9) -
    (4*point^3+15*point^2+14*point+1)
def remainder (t : ℝ) :=
  (33*top-7)+(28*top-5)*(t+2*point)+
    (9*top-1)*(t^2+2*t*point+3*point^2)+
    top*(t^3+2*t^2*point+3*t*point^2+4*point^3)

theorem tangent (t : ℝ) :
    gap t = (t-point+slope)^2/2 + (gap point-slope^2/2)
          + (t-point)^2*(remainder t-1/2) := by
  unfold gap A Bden slope remainder
  ring

theorem remainder_pos {t : ℝ} (ht : 0 ≤ t) : 1/2 ≤ remainder t := by
  have he : remainder t =
      remainder 0 +
      ((28*top-5)+2*point*(9*top-1)+3*point^2*top)*t +
      (9*top-1+2*point*top)*t^2 + top*t^3 := by
    unfold remainder
    ring
  rw [he]
  have h₀ : (1:ℝ)/2 ≤ remainder 0 := by norm_num [remainder, point, top]
  have h₁ : 0 ≤ (28*top-5)+2*point*(9*top-1)+3*point^2*top :=
    by norm_num [point,top]
  have h₂ : 0 ≤ 9*top-1+2*point*top := by norm_num [point,top]
  have h₃ : 0 ≤ top := by norm_num [top]
  exact le_trans h₀ (le_trans (le_add_of_nonneg_right (mul_nonneg h₁ ht))
    (le_trans (le_add_of_nonneg_right (mul_nonneg h₂ (sq_nonneg t)))
      (le_add_of_nonneg_right (mul_nonneg h₃ (pow_nonneg ht _)))))

theorem curve_lt {t : ℝ} (ht : 0 < t) : curve t < top := by
  have hp : 0 < A t*Bden t := by unfold A Bden; positivity
  apply (div_lt_iff₀ hp).mpr
  change (Bden t-2*A t)*(t+1) < top*(A t*Bden t)
  apply sub_pos.mp
  change 0 < gap t
  rw [tangent]
  have h : 0 < gap point-slope^2/2 := by norm_num [gap,A,Bden,point,slope,top]
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (by positivity) h)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (remainder_pos ht.le)))

theorem witness : 15811580413565/10^14 < curve point := by
  norm_num [curve,A,Bden,point]

theorem spectral_polynomial {r : ℝ} (hl : 11/50 ≤ r) (hu : r ≤ 2/5) :
    (4-6*r^2)*(3*(r-21/100)/2) ≤ 20*r^3 := by
  let a := r-11/50
  let b := 2/5-r
  have ha : 0 ≤ a := sub_nonneg.mpr hl
  have hb : 0 ≤ b := sub_nonneg.mpr hu
  apply sub_nonneg.mp
  rw [show 20*r^3-(4-6*r^2)*(3*(r-21/100)/2) =
      39329/1458*b^3+17/486*a*b^2+3640/243*a^2*b+51700/729*a^3 by
        unfold a b
        ring]
  positivity

theorem spectral_step {r x z u F K ξ : ℝ} (hr : 0 ≤ r) (hx : r^2 ≤ x)
    (hf : r-F ≤ 2*r^2) (hk : 0 ≤ K) (hp : (4-6*r^2)*K ≤ 20*r^3)
    (ht : x^2+ξ^4 ≤ u) (hz : r*x+(r-ξ)*(x-r^2) ≤ z)
    (hpath : z-u+K*(x-r^2) ≤ F*x) :
    (r-F)*x + (4/5)*K*(x-r^2) ≤ u := by
  rcases le_total ξ (r+K/5) with h | h
  · have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx)
    linarith only [hz,hpath,hh]
  · have h₁ := pow_le_pow_left₀ (show 0 ≤ r+K/5 by positivity) h 4
    have h₂ := mul_le_mul_of_nonneg_right hp hk
    have h₃ := mul_le_mul_of_nonneg_right hf (le_trans (sq_nonneg _) hx)
    have h₄ := sq_nonneg (x-r^2-2*K/5)
    have h₅ : 0 ≤ r*K^3 := by positivity
    linarith only [h₁,h₂,h₃,h₄,h₅,ht,show 0 ≤ K^4 by positivity]

end
end L128.Paths
#print axioms L128.Paths.curve_lt
#print axioms L128.Paths.witness
#print axioms L128.Paths.spectral_polynomial
#print axioms L128.Paths.spectral_step
