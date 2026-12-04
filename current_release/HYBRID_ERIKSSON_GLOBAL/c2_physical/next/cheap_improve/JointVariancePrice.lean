import TiltedCheapMoment
namespace CheapDiscount
open CheapCutTwoRoots
variable {I : Type} [Fintype I]

/-- A scalar upper envelope for a joint site purchase is integrated on one and the
same weighted graph. The floor on dW can come from the physical anchored half. -/
theorem joint_site_variance (q:Law I) (d W e:I→ℝ) {r t b lam z L D h:ℝ}
    (mean:q.E d=r) (moment:q.E e=q.E (fun v=>d v^2))
    (lw:q.E W≤L) (price0:0≤t) (dprice:0≤z)
    (floor:r-D≤2*q.E (fun v=>d v*W v))
    (site:∀ v,d v^2+(z*d v-t)*W v+lam*(e v-d v^2)-b*(d v-r)≤h):
    q.E (fun v=>(d v-r)^2)≤h+t*L-z*(r-D)/2-r^2 := by
  have reform v:d v^2+(z*d v-t)*W v+lam*(e v-d v^2)-b*(d v-r)=
      d v^2+(z*(d v*W v)-t*W v)+lam*(e v-d v^2)-b*(d v-r):=by ring
  have bound:=q.mono site
  simp only [reform,Law.add,Law.sub,Law.scale,Law.const,moment,mean,sub_self,mul_zero,
    add_zero,sub_zero] at bound
  have vform v:(d v-r)^2=d v^2-(2*r)*d v+r^2:=by ring
  simp only [vform,Law.add,Law.sub,Law.scale,Law.const,mean]
  nlinarith only [bound,mul_le_mul_of_nonneg_left lw price0,
    mul_le_mul_of_nonneg_left floor dprice]
end CheapDiscount
#print axioms CheapDiscount.joint_site_variance

