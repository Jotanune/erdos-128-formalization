import BiasedRoot
open Finset R3Spectral CheapCutTwoRoots
namespace CheapDiscount
open SparseHalfSuite SparseHalfSuite.Cuts
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Changing only the law of the second root leaves the shore laws and all physical cuts untouched. -/
theorem arbitrary_root_cut (A:M I) (w:V I) (S:Finset I) (p q τ:Law I) {x y i:ℝ}
    (sy:∀ v z,A v z=A z v) (bit:∀ v z,A v z=0 ∨ A v z=1)
    (tr:∀ b v z,A b v*A b z*A v z=0)
    (x0:0<x) (y0:0<y) (wx:∀ v,shore w S v=x*p.w v) (wy:∀ v,shore w Sᶜ v=y*q.w v)
    (minim:∀ Z:Finset I,i ≤ insideCost A w Z) :
    let F:=signF A
    let M:=fun z=>p.E (fun b=>F b z)
    let θ:=backward τ F M
    i≤x^2*biasH p τ A/2+y^2*p.E (defect q A)/2+
      x*y*(1+p.E (fun b=>q.E (F b)*(1-θ b))-τ.E (fun v=>q.E (fun z=>corr p.w F v z^2)))/4 := by
  dsimp only
  classical
  let F:=signF A
  let Z a y0 v:=if v∈S then xColor F a y0 v else yColor F a v
  have sbit a y0 v: Z a y0 v=1∨Z a y0 v= -1 := by
    by_cases h:v∈S
    · simp only [Z,h,if_true,xColor]
      change -(signF A v y0*signF A a y0)=1 ∨ -(signF A v y0*signF A a y0)= -1
      rcases signed_bit A bit v y0 with h|h <;> rcases signed_bit A bit a y0 with k|k <;> norm_num [h,k]
    · simpa only [Z,h,if_false,yColor] using signed_bit A bit a v
  have decomp v:w v=x*p.w v+y*q.w v := by
    rw [←wx,←wy];exact (congrFun (shore_decomposition w S) v).symm
  have xIn v (hp:p.w v≠0) : v∈S := by
    by_contra off
    have h:=wx v
    rw [shore,if_neg off] at h
    exact (mul_ne_zero x0.ne' hp) h.symm
  have yOut v (hp:q.w v≠0) : v∉S := by
    intro on
    have h:=wy v
    simp [shore,on] at h
    exact h.elim y0.ne' hp
  let xx a y0 b c:=A b c*same (xColor F a y0 b) (xColor F a y0 c)
  let yy a v z:=A v z*same (yColor F a v) (yColor F a z)
  let xy a y0 b z:=A b z*same (xColor F a y0 b) (yColor F a z)
  have leaf a y0 : 2*i≤x^2*E2 p (xx a y0)+y^2*E2 q (yy a)+2*x*y*p.E (fun b=>q.E (xy a y0 b)) := by
    let f v z:=A v z*same (Z a y0 v) (Z a y0 z)
    have h:=minim (univ.filter fun v=>Z a y0 v=1)
    rw [signs_cost A w _ (sbit _ _)] at h
    have mixed:=raw_mix p q f x y w decomp (fun v z=>by dsimp [f,same];rw [sy v z,mul_comm (Z a y0 v)])
    have left:E2 p f=E2 p (xx a y0) := supported2 p p _ _ fun v z hv hz=>by simp [f,xx,Z,xIn v hv,xIn z hz]
    have right:E2 q f=E2 q (yy a) := supported2 q q _ _ fun v z hv hz=>by simp [f,yy,Z,yOut v hv,yOut z hz]
    have cross:p.E (fun v=>q.E (f v))=p.E (fun b=>q.E (xy a y0 b)) := supported2 p q _ _ fun v z hv hz=>by simp [f,xy,Z,xIn v hv,yOut z hz]
    change i≤raw w w f/2 at h
    rw [mixed,left,right,cross] at h
    linarith only [h]
  have average:=p.mono (fun a=>τ.mono (leaf a))
  simp only [Law.const,Law.add,Law.scale] at average
  obtain ⟨lx,_⟩:=internal_bills p τ A sy bit tr
  obtain ⟨_,ly⟩:=internal_bills p q A sy bit tr
  have cost:=mixed_cross_identity p q τ A
  change _≤x^2*(p.E (fun a=>τ.E (fun z=>E2 p (xx a z))))+y^2*(p.E (fun a=>E2 q (yy a)))+2*x*y*mixedFour p q τ xy at average
  change p.E (fun a=>τ.E (fun z=>E2 p (xx a z)))≤biasH p τ A at lx
  change p.E (fun a=>q.E (fun _=>E2 q (yy a)))=_ at ly
  change mixedFour p q τ xy=_ at cost
  simp only [Law.const] at ly
  rw [ly,cost] at average
  nlinarith only [average,mul_le_mul_of_nonneg_left lx (sq_nonneg x)]

omit [DecidableEq I] in
theorem degree_bias_absolute (p q:Law I) (A:I→I→ℝ) (sy:∀ u v,A u v=A v u)
    (bit:∀ v z,A v z=0 ∨ A v z=1) (tr:∀ b v z,A b v*A b z*A v z=0)
    {r:ℝ} (rp:0<r) (non:∀ z,0≤degrees q A z) (density:E2 q A=r) :
    biasH p (biased q _ r non rp density) A=p.E (defect q A)/r := by
  unfold biasH
  have ab (b:I) : |(biased q _ r non rp density).E (signF A b)| = (defect q A b)*(1/r) := by
    rw [biased_sign q A sy rp non density b,abs_div,abs_neg,abs_of_nonneg (defect_positive q A bit tr b),abs_of_pos rp];ring
  rw [p.cong ab,p.scaleR];ring
end CheapDiscount
#print axioms CheapDiscount.arbitrary_root_cut
#print axioms CheapDiscount.degree_bias_absolute

