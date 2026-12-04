import AnchoredCoverageCap
namespace CheapDiscount
open CheapCutTwoRoots
variable {I : Type} [Fintype I]

theorem anchored_two_sided_price (ν:Law I) (d W:I→ℝ) {r q h c a:ℝ}
    (mean:ν.E d=r) (qh:q≤h) (low:∀ v,a*d v≤W v) (high:∀ v,q≤d v → W v≤1-c) :
    ν.E (fun v=>d v*W v)≤h*ν.E W+(1-c)*(r-h)
      +(1-c-a*h)*ν.E (fun v=>max 0 (h-d v))+a*ν.E (fun v=>(max 0 (h-d v))^2) := by
  have point v:d v*W v≤h*W v+(1-c)*(d v-h)+(1-c-a*h)*max 0 (h-d v)+a*(max 0 (h-d v))^2 := by
    rcases le_or_gt (d v) h with l|u
    · rw [max_eq_right (sub_nonneg.mpr l)]
      nlinarith only [mul_le_mul_of_nonpos_left (low v) (sub_nonpos.mpr l)]
    · rw [max_eq_left (sub_nonpos.mpr u.le)]
      nlinarith only [mul_le_mul_of_nonneg_left (high v (qh.trans u.le)) (sub_nonneg.mpr u.le)]
  simpa only [Law.add,Law.scale,Law.sub,Law.const,mean] using ν.mono point

theorem upper_shortfall_second (ν:Law I) (d:I→ℝ) {r h:ℝ} (mean:ν.E d=r) :
    ν.E (fun v=>(max 0 (h-d v))^2)≤ν.E (fun v=>(d v-r)^2)+(max 0 (h-r))^2 := by
  rcases le_or_gt h r with l|u
  · rw [max_eq_left (sub_nonpos.mpr l),zero_pow (by decide : 2≠0),add_zero]
    apply ν.mono
    intro v
    rcases le_or_gt h (d v) with hh|ll
    · rw [max_eq_left (sub_nonpos.mpr hh),zero_pow (by decide : 2≠0)]
      exact sq_nonneg _
    · rw [max_eq_right (sub_nonneg.mpr ll.le)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr l) (show 0≤r+h-2*d v by linarith)]
  · rw [max_eq_right (sub_nonneg.mpr u.le)]
    have pt v:(max 0 (h-d v))^2≤(d v-h)^2:=by
      rcases le_or_gt h (d v) with hh|ll
      · rw [max_eq_left (sub_nonpos.mpr hh),zero_pow (by decide : 2≠0)]
        exact sq_nonneg _
      · rw [max_eq_right (sub_nonneg.mpr ll.le)];ring_nf; rfl
    have form v:(d v-h)^2=(d v-r)^2+2*(r-h)*(d v-r)+(h-r)^2:=by ring
    have all:=ν.mono pt
    simpa only [form,Law.add,Law.scale,Law.sub,Law.const,mean,sub_self,mul_zero,add_zero] using all
end CheapDiscount
#print axioms CheapDiscount.anchored_two_sided_price
#print axioms CheapDiscount.upper_shortfall_second

