import Curve.Spend

/- Two Schur forms and the retained-neighbourhood form. We clear the
small pivots by multiplication, never assuming a positive reserve
density or positive imbalance. -/
namespace L128.Curve.Reserve
open Erdos128 Universal
noncomputable section
set_option maxHeartbeats 1500000
variable {u m B v H A T x y z k : ℝ}

theorem square (hx : 0 ≤ x) (hz : 0 ≤ z) (hdet : y^2 ≤ x*z) (f c : ℝ) :
    0 ≤ x*f^2-2*y*c*f+z*c^2 := by
  rcases hx.eq_or_lt with h|h
  · have hy : y=0 := by nlinarith only [hdet,congrArg (fun t => t*z) h]
    simpa [← h,hy] using mul_nonneg hz (sq_nonneg c)
  apply le_of_mul_le_mul_left _ h
  linarith only [sq_nonneg (x*f-y*c),mul_le_mul_of_nonneg_right hdet (sq_nonneg c)]

theorem basic_schur (hu : 0 ≤ u) (hm : 0 ≤ m) (hp : 0 < B) (hv : 0 ≤ v)
    (ht : u*m*v*delta u m B v ≤ T) (f c : ℝ) :
    0 ≤ T*f^2-2*u*m*v*c*f+B^2*(u*m+v)*c^2 := by
  have hd : 0 ≤ delta u m B v := delta_nonneg hu hm hv
  have hb : 0 ≤ B^2*(u*m+v) := by positivity
  have det : (u*m*v)^2 ≤ T*(B^2*(u*m+v)) := by
    linarith only [congrArg (fun z => u*m*v*z) (delta_eq hu hm hp hv),
      mul_le_mul_of_nonneg_right ht hb]
  linarith only [square ((show 0 ≤ u*m*v*delta u m B v by positivity).trans ht) hb det f c]

theorem options (hu : 0 ≤ u) (hm : 0 < m) (hB : B=m+u) (hB' : B ≤ 6*m)
    (hv : 0 ≤ v) (hv' : v ≤ B^2/8) (ho : H=u*B+7*v ∨ H=(15/8)*u*B+v) :
    B^2*(u*m+v)+u*m*v ≤ H*B*m := by
  have hp : 0 < B := by linarith
  rcases ho with h|h
  · rw [h]
    linarith only [mul_le_mul_of_nonneg_right hB' (mul_nonneg hp.le hv),
      mul_le_mul_of_nonneg_right (show u ≤ B by linarith) (mul_nonneg hm.le hv)]
  · rw [h]
    have hh : v*(B+m) ≤ (B^2/8)*(7*m) :=
      mul_le_mul hv' (by linarith only [hB']) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh hu,congrArg (fun z => B*v*z) hB]

theorem strong_pivot (hu : 0 ≤ u) (hm : 0 < m) (hp : 0 < B) (hv : 0 ≤ v)
    (ho : B^2*(u*m+v)+u*m*v ≤ H*B*m) :
    u*v*(1+delta u m B v) ≤ H*B*delta u m B v := by
  have hd : 0 ≤ delta u m B v := delta_nonneg hu hm.le hv
  apply le_of_mul_le_mul_left _ hm
  linarith only [mul_le_mul_of_nonneg_right ho hd,delta_eq hu hm.le hp hv]

theorem retain_core (hk : 0 ≤ k) (hp : 0 < B) (hx : 0 ≤ x) (hh : 0 ≤ H)
    (ho : k*(1+x) ≤ H*B*x) (f c l : ℝ) :
    0 ≤ k/B*(1+x)*f^2+k*c*(B*c-2*f-2*l)+H*l^2 := by
  have hdet : (k*(1+x))^2 ≤ k*B*x*(H*(1+x)) := by
    linarith only [mul_le_mul_of_nonneg_left ho (show 0 ≤ k*(1+x) by positivity)]
  have hs := square (by positivity) (by positivity) hdet c l
  apply le_of_mul_le_mul_left _ (show 0 < 1+x by positivity)
  have he := mul_nonneg (div_nonneg hk hp.le) (sq_nonneg ((1+x)*f-B*c))
  have hz := congrArg (fun z => z*(B*c^2-2*(1+x)*f*c)) (mul_div_cancel₀ k hp.ne')
  linarith only [hs,he,hz]

theorem retain_strong (hu : 0 ≤ u) (hm : 0 < m) (hB : B=m+u) (hB' : B ≤ 6*m)
    (hv : 0 ≤ v) (hv' : v ≤ B^2/8) (ho : H=u*B+7*v ∨ H=(15/8)*u*B+v)
    (ht : 2*(23/1000)*u/m+(u*v/B)*(1+delta u m B v) ≤ A)
    (f h c l : ℝ) :
    0 ≤ A*f^2+2*(23/1000)*u*h*(m*h-2*f)+u*v*c*(B*c-2*f-2*l)+H*l^2 := by
  have hp : 0 < B := by linarith
  have hh : 0 ≤ H := by rcases ho with h|h <;> rw [h] <;> positivity
  have ho' := strong_pivot hu hm hp hv (options hu hm hB hB' hv hv' ho)
  have hc := retain_core (mul_nonneg hu hv) hp (delta_nonneg hu hm.le hv) hh ho' f c l
  have he := mul_nonneg (show 0 ≤ 2*(23/1000)*u/m by positivity) (sq_nonneg (m*h-f))
  have hz := congrArg (fun z => z*(m*h^2-2*h*f)) (mul_div_cancel₀ (2*(23/1000)*u) hm.ne')
  linarith only [hc,he,hz,mul_le_mul_of_nonneg_right ht (sq_nonneg f)]

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.basic_schur
#print axioms L128.Curve.Reserve.retain_strong
