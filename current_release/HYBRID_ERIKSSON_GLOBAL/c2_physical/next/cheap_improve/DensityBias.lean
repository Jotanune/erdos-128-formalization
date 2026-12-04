import CutCoverageVariance
import BiasProjection
namespace CheapDiscount
open CheapCutTwoRoots
variable {I : Type} [Fintype I]

/-- Joint signed-bias estimate at a single cut. The parameter u may be any actual
or certified upper bound for the square root of the tilted second moment. -/
theorem signed_density_bias (p q τ:Law I) (F:I→I→ℝ) (bit:∀ b v,F b v ^2=1)
    {m u:ℝ} (mupper:∀ b,q.E (F b)≤m) (u0:0≤u) :
    let M:=forward p F (fun _=>1)
    let θ:=backward τ F M
    let h:=τ.E (fun v=>M v^2)
    let a:=p.E (fun b=>q.E (F b))
    h≤u^2 → p.E (fun b=>q.E (F b)*(1-θ b))≤a+(m-a)*u-m*h := by
  intro M θ h a cap
  have mh:p.E θ=h:=by simpa only [M,θ,h,pow_two,one_mul] using (adj p τ F (fun _=>1) M).symm
  have upper b:θ b≤u:=by
    have cs:=finite_cs τ (F b) M
    simp only [bit,Law.const,one_mul] at cs
    change (θ b)^2≤h at cs
    by_contra! hbad
    nlinarith only [cs,cap,mul_pos (sub_pos.mpr hbad) (show 0<θ b+u by linarith)]
  have point b:(m-q.E (F b))*θ b≤(m-q.E (F b))*u:=
    mul_le_mul_of_nonneg_left (upper b) (sub_nonneg.mpr (mupper b))
  have exp b:q.E (F b)*(1-θ b)=q.E (F b)+(m-q.E (F b))*θ b-m*θ b:=by ring
  have sum:=p.mono point
  rw [p.scaleR,p.sub,p.const] at sum
  simp only [exp,Law.sub,Law.add,Law.scale,mh]
  dsimp only [a];linarith only [sum]

theorem tilt_bounded_second (q:Law I) (d M:I→ℝ) {r:ℝ} (rp:0<r) (d0:∀ v,0≤d v)
    (de:q.E d=r) (s:∀ v,M v^2≤1) :
    let τ:=biased q d r d0 rp de
    let n:=q.E (fun v=>M v^2)
    let h:=τ.E (fun v=>M v^2)
    let V:=q.E (fun v=>(d v-r)^2)
    4*(r*(h-n))^2≤V := by
  intro τ n h V
  have bound v:(M v^2-1/2)^2≤1/4:=by nlinarith only [mul_nonneg (sq_nonneg (M v)) (sub_nonneg.mpr (s v))]
  have ub: q.E (fun v=>(M v^2-1/2)^2)≤1/4:=(q.mono bound).trans_eq (q.const _)
  have ex v:(d v-r)*(M v^2-1/2)=d v*M v^2-r*M v^2-d v*(1/2)+r*(1/2):=by ring
  have cov:=finite_cs q (fun v=>d v-r) (fun v=>M v^2-1/2)
  simp only [ex,Law.add,Law.sub,Law.scale,Law.scaleR,Law.const,de,sub_add_cancel] at cov
  have id:r*(h-n)=q.E (fun v=>d v*M v^2)-r*n:=by
    change r*(τ.E _-n)=_;rw [biased_E];field_simp
  have v0:0≤V:=q.nonneg fun v=>sq_nonneg _
  rw [id];change (q.E (fun v=>d v*M v^2)-r*n)^2≤V*q.E (fun v=>(M v^2-1/2)^2) at cov
  nlinarith only [cov,mul_le_mul_of_nonneg_left ub v0]
end CheapDiscount
#print axioms CheapDiscount.signed_density_bias
#print axioms CheapDiscount.tilt_bounded_second
