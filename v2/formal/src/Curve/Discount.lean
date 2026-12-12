import Universal.Sampling

/- A variational identity for the reserve discount. Maximizing a continuous
quadratic jointly with its scalar parameter also handles zero capacities. -/
namespace L128.Curve.Reserve
open Erdos128 Universal Universal.Fill
noncomputable section
set_option maxHeartbeats 1500000

def variance (q : ℝ) := q*(1-q)
def discount (q r : ℝ) := (variance q)^2*r^2/(4*variance q+r)
def tangent (q r : ℝ) := (variance q)*r/(4*variance q+r)
def score (q z M p : ℝ) := (2*z*variance q-z^2)*p-4*variance q*z^2*M^2

variable {q r s z v M p a t : ℝ}

theorem variance_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ variance q := mul_nonneg hq (sub_nonneg.mpr hq')

theorem variance_flip (q : ℝ) : variance (1-q) = variance q := by
  unfold variance
  ring

theorem discount_flip (q r : ℝ) : discount (1-q) r = discount q r := by
  unfold discount
  rw [variance_flip]

theorem discount_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 ≤ r) :
    0 ≤ discount q r := by
  have hv := variance_nonneg hq hq'
  unfold discount
  positivity

theorem discount_pos (hv : 0 < variance q) (hr : 0 < r) : 0 < discount q r := by
  unfold discount
  positivity

theorem tangent_bounds (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 < r) :
    0 ≤ tangent q r ∧ tangent q r ≤ 1 := by
  have hv := variance_nonneg hq hq'
  have hu : variance q ≤ 1 := mul_le_one₀ hq' (sub_nonneg.mpr hq') (by linarith)
  unfold tangent
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    (by linarith only [mul_le_of_le_one_left hr.le hu,hv])⟩

theorem supporting (hv : 0 ≤ variance q) (hr : 0 ≤ r) (z : ℝ) :
    2*z*(variance q*r)-z^2*(4*variance q+r) ≤ discount q r := by
  have hc : 0 ≤ 4*variance q+r := by positivity
  rcases hc.eq_or_lt with h|h
  · have hz : r = 0 := by linarith
    simp [hz,discount]
    exact mul_nonneg (sq_nonneg _) (by positivity)
  rw [discount,le_div_iff₀ h]
  linarith only [sq_nonneg (variance q*r-z*(4*variance q+r))]

theorem attained (hv : 0 ≤ variance q) (hr : 0 < r) :
    score q (tangent q r) M (M^2*r) = M^2*discount q r := by
  have hp : 0 < 4*variance q+r := by positivity
  unfold score tangent discount
  field_simp
  ring

theorem dominates (hv : 0 ≤ variance q) (hr : 0 ≤ r) (z : ℝ) :
    score q z M (M^2*r) ≤ M^2*discount q r := by
  unfold score
  linarith only [mul_le_mul_of_nonneg_left (supporting hv hr z) (sq_nonneg M)]

theorem site_algebra (hv : 0 < variance q) (hr : 0 < r)
    (h : 4*variance q*(tangent q r)^2 ≤
        (2*tangent q r*variance q-(tangent q r)^2)*a) :
    4*variance q*r ≤ (8*variance q+r)*a := by
  have hp : 0 < 4*variance q+r := by positivity
  have hh : tangent q r*(4*variance q+r) = variance q*r := div_mul_cancel₀ _ hp.ne'
  have he : (2*tangent q r*variance q-(tangent q r)^2)*(4*variance q+r)^2 =
       (8*variance q+r)*(variance q)^2*r := by
    calc
      _ = 2*(tangent q r*(4*variance q+r))*variance q*(4*variance q+r) -
         (tangent q r*(4*variance q+r))^2 := by ring
      _ = _ := by rw [hh]; ring
  apply le_of_mul_le_mul_left _ (show 0 < (variance q)^2*r by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (4*variance q+r)),
    congrArg (fun z => z*a) he,congrArg (fun z => 4*variance q*z^2) hh]

theorem first_order (hv : 0 < v) (h : ∀ x : ℝ, 0 ≤ x → x ≤ v → 0 ≤ x*(t*x-s)) :
    s ≤ 0 := by
  by_contra! hs
  have hpos : 0 < |t|+1 := by positivity
  let x := min v (s/(|t|+1))
  have hx : 0 < x := lt_min hv (div_pos hs hpos)
  have he : x*(|t|+1) ≤ s := (le_div_iff₀ hpos).mp (min_le_right _ _)
  have hc : t*x < s := by
    linarith only [he,hx,mul_le_mul_of_nonneg_right (le_abs_self t) hx.le]
  exact (mul_neg_of_pos_of_neg hx (sub_neg.mpr hc)).not_ge (h x hx.le (min_le_left _ _))

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.supporting
#print axioms L128.Curve.Reserve.site_algebra

