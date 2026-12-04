import RootCross
import RootInteriors
import Main_MinCut
open Finset R3Spectral
namespace CheapCutTwoRoots
open SparseHalfSuite SparseHalfSuite.Cuts
variable {I : Type} [Fintype I] [DecidableEq I]

def raw (V W:I→ℝ) (f:I→I→ℝ) := avg V (fun b=>avg W (f b))
noncomputable def same (v z:ℝ) := (1+v*z)/2

theorem signs_cost (A:M I) (w:V I) (Z:I→ℝ) (valid:∀ b,Z b=1∨Z b= -1) :
    insideCost A w (univ.filter fun v=>Z v=1)=raw w w (fun v z=>A v z*same (Z v) (Z z))/2 := by
  classical
  unfold insideCost energy R4Rounding.cost form row raw CheapCutTwoRoots.avg
  rw [←add_div]
  congr 1
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro v _
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro z _
  rcases valid v with hv|hv <;> rcases valid z with hz|hz <;> norm_num [same,shore,hv,hz] <;> ring_nf <;> simp

omit [DecidableEq I] in
theorem raw_mix (p q:Law I) (f:I→I→ℝ) (x y:ℝ) (w:I→ℝ) (decomp:∀ b,w b=x*p.w b+y*q.w b)
    (sym:∀ v z,f v z=f z v) :
    raw w w f=x^2*E2 p f+y^2*E2 q f+2*x*y*p.E (fun b=>q.E (f b)) := by
  have mix (g:I→ℝ) : avg w g=x*p.E g+y*q.E g := by
    simp only [avg,decomp,add_mul,mul_assoc,sum_add_distrib,←mul_sum,Law.E]
  have mixed : q.E (fun b=>p.E (f b))=p.E (fun b=>q.E (f b)) := by
    rw [q.swapE p f]
    exact p.cong fun z=>q.cong fun b=>sym b z
  simp only [raw,mix,Law.add,Law.scale,mixed]
  change x*(x*E2 p f+y*p.E (fun b=>q.E (f b)))+y*(x*p.E (fun b=>q.E (f b))+y*E2 q f)=_
  ring

omit [DecidableEq I] in
theorem supported2 (p q:Law I) (f g:I→I→ℝ) (same_on:∀ v z,p.w v≠0→q.w z≠0→f v z=g v z) :
    p.E (fun v=>q.E (f v))=p.E (fun v=>q.E (g v)) := by
  unfold Law.E avg
  apply sum_congr rfl;intro v _
  by_cases hv:p.w v=0
  · simp [hv]
  congr 1
  apply sum_congr rfl;intro z _
  by_cases hz:q.w z=0
  · simp [hz]
  rw [same_on v z hv hz]

theorem cut_average_bound (A:M I) (w:V I) (S:Finset I) (p q:Law I) {x y i:ℝ}
    (sy:∀ v z,A v z=A z v) (bit:∀ v z,A v z=0 ∨ A v z=1)
    (tr:∀ b v z,A b v*A b z*A v z=0)
    (x0:0<x) (y0:0<y) (wx:∀ v,shore w S v=x*p.w v) (wy:∀ v,shore w Sᶜ v=y*q.w v)
    (minim:∀ Z:Finset I,i ≤ insideCost A w Z) :
    i≤x^2*biasH p q A/2+y^2*p.E (defect q A)/2+
      x*y*(1+2*biasH p q A-E2 q (fun v z=>corr p.w (signF A) v z^2))/4 := by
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
  have avg:=p.mono (fun a=>q.mono (leaf a))
  simp only [Law.const,Law.add,Law.scale] at avg
  obtain ⟨lx,ly⟩:=internal_bills p q A sy bit tr
  have cost:=cross_cut p q A bit
  change _≤x^2*(p.E (fun a=>q.E (fun z=>E2 p (xx a z))))+y^2*(p.E (fun a=>E2 q (yy a)))+2*x*y*four p q xy at avg
  change p.E (fun a=>q.E (fun z=>E2 p (xx a z)))≤biasH p q A at lx
  change p.E (fun a=>q.E (fun _=>E2 q (yy a)))=_ at ly
  change four p q xy≤_ at cost
  simp only [Law.const] at ly
  rw [ly] at avg
  nlinarith only [avg,mul_le_mul_of_nonneg_left lx (sq_nonneg x),mul_le_mul_of_nonneg_left cost (mul_nonneg x0.le y0.le)]
end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.cut_average_bound




