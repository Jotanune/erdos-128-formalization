import VarianceAndTail
namespace CheapDiscount
open CheapCutTwoRoots
variable {I : Type} [Fintype I]

/-- Every translate of the degree-centered quadratic is admissible, with an explicit
variance penalty. The high-branch price is the original physical neighborhood purchase. -/
theorem translated_variance (q:Law I) (d e:I→ℝ) {r s μ K t γ h:ℝ}
    (mean:q.E d=r) (moment:q.E e=q.E (fun v=>d v^2)) (γ1:γ≤1)
    (low:∀ v,d v≤t → e v≤μ-K*(1-d v)^2)
    (high:∀ v,t<d v → e v≤s*d v)
    (quad:∀ v,d v≤t → 0≤K*(1-d v)^2-μ+s*d v+(1-γ)*(d v-r-h)^2) :
    γ*q.E (fun v=>(d v-r)^2)≤r*(s-r)+(1-γ)*h^2 := by
  let V:=q.E (fun v=>(d v-r)^2)
  have both v:e v≤s*d v+(1-γ)*(d v-r-h)^2 := by
    rcases le_or_gt (d v) t with l|u
    · nlinarith only [low v l,quad v l]
    · linarith only [high v u,mul_nonneg (sub_nonneg.mpr γ1) (sq_nonneg (d v-r-h))]
  have fav v:d v^2=(d v-r)^2+(2*r)*(d v-r)+r^2:=by ring
  have original:q.E (fun v=>d v^2)=V+r^2:=by
    simp only [fav,Law.add,Law.scale,Law.sub,mean,Law.const,sub_self,mul_zero,add_zero];rfl
  have shift v:(d v-r-h)^2=(d v-r)^2-(2*h)*(d v-r)+h^2:=by ring
  have translate:q.E (fun v=>(d v-r-h)^2)=V+h^2:=by
    simp only [shift,Law.add,Law.scale,Law.sub,mean,Law.const,sub_self,mul_zero,sub_zero];rfl
  have bound:=q.mono both
  simp only [Law.add,Law.scale,mean,moment,original,translate] at bound
  change γ*V≤_;nlinarith only [bound]
end CheapDiscount
#print axioms CheapDiscount.translated_variance
