import BiasedGraph
namespace CheapDiscount
open CheapCutTwoRoots
variable {I : Type} [Fintype I]

/-- Joint bounds for the cross-cost correction and the second moment in the unweighted shore law. -/
theorem projection (p q:Law I) (d:I→ℝ) {r:ℝ} (rp:0<r) (d0:∀ v,0≤d v) (de:q.E d=r)
    (F:I→I→ℝ) (sign:∀ b v,|F b v|=1)
    (nonpos:∀ b,(biased q d r d0 rp de).E (F b)≤0) :
    let τ:=biased q d r d0 rp de
    let M:=forward p F (fun _=>1)
    let θ:=backward τ F M
    let N:=forward p F (fun b=>1-θ b)
    let n:=q.E (fun v=>N v^2)
    let B:=p.E (fun b=>q.E (F b)*(1-θ b))
    let V:=q.E (fun v=>(d v-r)^2)
    (0≤B → (r*B)^2≤V*n) ∧ (4/27≤n → (r*(n-4/27))^2≤V*n) := by
  intro τ M θ N n B V
  have sm (v:I):|M v|≤1 := by
    apply (p.abs_le _).trans
    change p.E (fun b=>|F b v*1|)≤1
    simp only [mul_one,sign,Law.const,le_refl]
  have sb b : θ b≤1 := by
    apply (τ.mono (g:=fun _=>1) _).trans_eq (τ.const _)
    intro v
    exact (le_abs_self _).trans (by rw [abs_mul,sign,one_mul];exact sm v)
  have thetaMean:p.E θ=τ.E (fun v=>M v^2) := by
    simpa only [M,θ,pow_two,one_mul] using (adj p τ F (fun _=>1) M).symm
  have non:p.E (fun b=>1-θ b)≤1 := by
    rw [p.sub,p.const,thetaMean];linarith only [τ.nonneg (f:=fun v=>M v^2) (fun v=>sq_nonneg _)]
  have nb (v:I):|N v|≤1 := by
    apply (p.abs_le _).trans
    apply (p.mono ?_).trans non
    intro b;rw [abs_mul,sign,one_mul,abs_of_nonneg (sub_nonneg.mpr (sb b))]
  have ns (v:I):N v^2≤1 := by
    obtain ⟨neg,pos⟩:=abs_le.mp (nb v)
    nlinarith only [mul_nonneg (by linarith : 0≤1+N v) (by linarith : 0≤1-N v)]
  have bound b v:(F b v)^2≤1 := by
    rw [←sq_abs,sign];norm_num
  have spec:τ.E (fun v=>N v^2)≤4/27 := four_twentyseven p τ F bound
  have beta:B=q.E N := by
    have eq (b:I):q.E (F b)*(1-θ b)=q.E (fun v=>F b v*(1-θ b)) := (q.scaleR _ _).symm
    exact (p.cong eq).trans (p.swapE q _)
  have tneg:τ.E N≤0 := by
    change τ.E (fun v=>p.E (fun b=>F b v*(1-θ b)))≤0
    rw [τ.swapE p];simp only [Law.scaleR]
    apply (p.mono (g:=fun _=>0) _).trans_eq (p.const _)
    intro b;exact mul_nonpos_of_nonpos_of_nonneg (nonpos b) (sub_nonneg.mpr (sb b))
  have trans (f:I→ℝ):r*(q.E f-τ.E f)=q.E (fun v=>(r-d v)*f v) := by
    rw [signed_shift,←q.scale]
    apply q.cong;intro v;field_simp
  have eqr (v:I):(r-d v)^2=(d v-r)^2:=by ring
  have hN:=finite_cs q (fun v=>r-d v) N
  simp only [eqr] at hN
  have h2:=finite_cs q (fun v=>r-d v) (fun v=>N v^2)
  simp only [eqr] at h2
  have small:=q.mono (fun v=>mul_le_of_le_one_left (sq_nonneg (N v)) (ns v))
  simp only [←sq] at small
  have h2':(q.E (fun v=>(r-d v)*N v^2))^2≤V*n :=
    h2.trans (mul_le_mul_of_nonneg_left small (q.nonneg fun v=>sq_nonneg _))
  constructor
  · intro b0
    have le:r*B≤q.E (fun v=>(r-d v)*N v) := by
      rw [←trans,beta];exact mul_le_mul_of_nonneg_left (by linarith) rp.le
    exact (pow_le_pow_left₀ (mul_nonneg rp.le b0) le 2).trans hN
  · intro nl
    have le:r*(n-4/27)≤q.E (fun v=>(r-d v)*N v^2) := by
      rw [←trans];exact mul_le_mul_of_nonneg_left (sub_le_sub_left spec n) rp.le
    exact (pow_le_pow_left₀ (mul_nonneg rp.le (sub_nonneg.mpr nl)) le 2).trans h2'

end CheapDiscount
#print axioms CheapDiscount.projection


