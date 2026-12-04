import BiasProjection
namespace CheapDiscount
open CheapCutTwoRoots
variable {I : Type} [Fintype I]

theorem sign_mean_bound (q:Law I) (d F:I→ℝ) {r:ℝ} (rp:0<r) (d0:∀ v,0≤d v)
    (de:q.E d=r) (sign:∀ v,|F v|=1) (nonpos:(biased q d r d0 rp de).E F≤0) :
    let V:=q.E (fun v=>(d v-r)^2)
    let m:=q.E F
    0≤m → (r^2+V)*m^2≤V := by
  intro V m hz
  have sq v:(F v)^2=1 := by rw [←sq_abs,sign];norm_num
  have cent v:(F v-m)^2=(F v)^2-(2*m)*F v+m^2 := by ring
  have fvar:q.E (fun v=>(F v-m)^2)=1-m^2 := by simp only [cent,sq,Law.add,Law.sub,Law.scale,Law.const];dsimp [m];ring
  have ex (v:I):(r-d v)*(F v-m)=(r*F v-d v*F v)-(r*m-d v*m) := by ring
  have cov:q.E (fun v=>(r-d v)*(F v-m))=r*m-q.E (fun v=>d v*F v) := by simp only [ex,Law.sub,Law.scale,Law.const,Law.scaleR,de,sub_self,sub_zero];rfl
  have non:q.E (fun v=>d v*F v)≤0 := by rw [biased_E] at nonpos;have h:=(div_le_iff₀ rp).mp nonpos;simpa only [zero_mul] using h
  have h:=finite_cs q (fun v=>r-d v) (fun v=>F v-m)
  rw [cov,fvar] at h
  have sqr v:(r-d v)^2=(d v-r)^2 := by ring
  simp only [sqr] at h
  have mul:=pow_le_pow_left₀ (mul_nonneg rp.le hz) (show r*m≤r*m-q.E (fun v=>d v*F v) by linarith) 2
  dsimp only [V];nlinarith only [h,mul]

theorem shore_bias_bounds (p q τ:Law I) (A:I→I→ℝ) (bit:∀ v z,A v z=0 ∨ A v z=1)
    {upper:ℝ} (up:0≤upper) (ub:∀ b,q.E (signF A b)≤upper) :
    let F:=signF A
    let M:=forward p F (fun _=>1)
    let θ:=backward τ F M
    q.E (coverage p A)≤(1+upper)/2 ∧ p.E (fun b=>q.E (F b)*(1-θ b))≤upper := by
  intro F M θ
  have equiv b:q.E (F b)=2*q.E (A b)-1 := by change q.E (fun z=>2*A b z-1)=_;rw [q.sub,q.scale,q.const]
  have count:=p.mono ub
  change p.E (fun b=>q.E (F b))≤p.E (fun _=>upper) at count
  simp only [equiv,Law.sub,Law.scale,Law.const] at count
  rw [p.swapE q] at count
  have sign b v:|F b v|=1 := by rcases bit b v with z|z <;> norm_num [F,signF,z]
  have sm v:|M v|≤1 := by
    apply (p.abs_le _).trans
    change p.E (fun b=>|F b v*1|)≤1
    simp only [mul_one,sign,Law.const,le_refl]
  have cap b:θ b≤1 := by
    apply (τ.mono (g:=fun _=>1) _).trans_eq (τ.const _)
    intro v;exact (le_abs_self _).trans (by rw [abs_mul,sign,one_mul];exact sm v)
  have thetaMean:p.E θ=τ.E (fun v=>M v^2) := by
    simpa only [M,θ,pow_two,one_mul] using (adj p τ F (fun _=>1) M).symm
  have non:p.E (fun b=>1-θ b)≤1 := by
    rw [p.sub,p.const,thetaMean];linarith only [τ.nonneg (f:=fun v=>M v^2) (fun v=>sq_nonneg _)]
  constructor
  · change q.E (fun v=>p.E (fun b=>A b v))≤_;linarith only [count]
  · have z:=p.mono (fun b=>mul_le_mul_of_nonneg_right (ub b) (sub_nonneg.mpr (cap b)))
    rw [p.scale] at z
    exact z.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left non up)
end CheapDiscount
#print axioms CheapDiscount.sign_mean_bound
#print axioms CheapDiscount.shore_bias_bounds

