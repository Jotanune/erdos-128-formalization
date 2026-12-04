import VarianceAndTail
namespace CheapDiscount

/-- The extra root multiplier u(d-r) has zero mean. This polynomial identity
controls the low-neighborhood branch when the unshifted discriminant changes sign. -/
theorem tilted_low {e d μ K u L:ℝ} (pos:0<1+K) (low:e≤μ-K*(1-d)^2)
    (test:4*(-(3+4*K)*μ^2+(1+3*K)*μ-K)+4*u*(K-(1+2*K)*μ)+u^2
       ≤4*(1+K)*L) :
    e-d^2+(2*μ+u)*(d-2*μ)≤L := by
  apply le_of_mul_le_mul_left (a:=4*(1+K)) _ (by linarith)
  have pay:=mul_le_mul_of_nonneg_left low (show 0≤4*(1+K) by linarith)
  have zero:=sq_nonneg (2*(1+K)*d-(2*(K+μ)+u))
  nlinarith only [test,pay,zero]

theorem tilted_high {e d r σ s q u:ℝ} (pay:e≤(r+σ)*d)
    (cap:σ≤s) (neg:s≤0) (dq:q≤d) (d0:0≤d) :
    e-d^2+(r+u)*(d-r)≤s*q+u^2/4 := by
  have sm:σ*d≤s*q:=(mul_le_mul_of_nonneg_right cap d0).trans (mul_le_mul_of_nonpos_left dq neg)
  nlinarith only [pay,sm,sq_nonneg (2*(d-r)-u)]

open CheapCutTwoRoots
variable {I : Type} [Fintype I]
theorem tilted_exclusion (q:Law I) (d e:I→ℝ) {r u b:ℝ} (mean:q.E d=r)
    (mom:q.E e=q.E (fun v=>d v^2)) (strict:b<0)
    (test:∀ v,e v-d v^2+(r+u)*(d v-r)≤b) : False := by
  have h:=q.mono test
  simp only [Law.add,Law.sub,Law.const,Law.scale,mean,mom,sub_self,mul_zero,add_zero] at h
  linarith only [h,strict]
end CheapDiscount
#print axioms CheapDiscount.tilted_low
#print axioms CheapDiscount.tilted_high
#print axioms CheapDiscount.tilted_exclusion
