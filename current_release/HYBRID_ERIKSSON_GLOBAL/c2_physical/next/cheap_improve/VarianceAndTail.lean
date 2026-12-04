import BiasedRoot
import Main_ForestPureMoment
open Finset CheapCutTwoRoots R3Spectral
namespace CheapDiscount
variable {I : Type} [Fintype I]

theorem finite_cs (q:Law I) (f g:I→ℝ) :
    (q.E (fun i=>f i*g i))^2≤q.E (fun i=>f i^2)*q.E (fun i=>g i^2) := by
  let s:=q.E (fun i=>f i*g i)
  have ex (i j:I) : (f i*g j-g i*f j)^2=
      (f i)^2*(g j)^2-(2*(f i*g i))*(f j*g j)+(g i)^2*(f j)^2 := by ring
  have n:=q.nonneg (f:=fun i=>q.E (fun j=>(f i*g j-g i*f j)^2)) (fun i=>q.nonneg fun j=>sq_nonneg _)
  simp only [ex,Law.add,Law.sub,Law.scale,Law.scaleR] at n
  nlinarith only [n]

theorem variance_bound (q:Law I) (d e : I→ℝ) {r s μ K γ quota:ℝ}
    (mean:q.E d=r) (mom:q.E e=q.E (fun i=>d i^2))
    (γ1:γ≤1)
    (low:∀ i,d i≤quota → e i≤μ-K*(1-d i)^2)
    (high:∀ i,quota<d i → e i≤s*d i)
    (guard:∀ i,d i≤quota → 0≤K*(1-d i)^2-μ+s*d i+(1-γ)*(d i-r)^2) :
    γ*q.E (fun i=>(d i-r)^2)≤r*(s-r) := by
  have point (i:I): e i-(d i)^2-(s-2*r)*(d i-r)+γ*(d i-r)^2≤r*(s-r) := by
    rcases le_or_gt (d i) quota with h|h
    · nlinarith only [guard i h,low i h]
    · nlinarith only [high i h,mul_nonneg (sub_nonneg.mpr γ1) (sq_nonneg (d i-r))]
  have z:=q.mono point
  simp only [Law.add,Law.sub,Law.scale,Law.const,mom,mean] at z
  linarith only [z]

theorem lower_shortfall (q:Law I) (d:I→ℝ) {r t:ℝ} (mean:q.E d=r) :
    let V:=q.E (fun i=>(d i-r)^2)
    let η:=q.E (fun i=>max 0 (t-d i))
    (2*η+r-t)^2≤(r-t)^2+V := by
  intro V η
  have ex (i:I) : 2*max 0 (t-d i)+(d i-t)=|d i-t| := by
    by_cases h:t≤d i
    · rw [max_eq_left (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)];ring
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h)),abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))];ring
  have m:=q.cong ex
  simp only [Law.add,Law.sub,Law.const,Law.scale,mean] at m
  have eq:2*η+r-t=q.E (fun i=>|d i-t|) := by dsimp [η];linarith only [m]
  have z:=q.sq_mean (fun i=>|d i-t|)
  simp only [sq_abs] at z
  rw [eq]
  have var (i:I):(d i-t)^2=(d i-r)^2+(2*(r-t))*(d i-r)+(r-t)^2 := by ring
  simp only [var,Law.add,Law.scale,Law.sub,mean,Law.const] at z
  dsimp only [V];linarith only [z]

theorem weighted_defect_square (q:Law I) (d g:I→ℝ) {r:ℝ}
    (g0:∀ i,0≤g i) (gd:∀ i,g i≤d i) :
    let D:=q.E g
    let D1:=q.E (fun i=>d i*g i)
    (D1-r*D)^2≤q.E (fun i=>(d i-r)^2)*D1 := by
  intro D D1
  have h:=finite_cs q (fun i=>d i-r) g
  have v:=q.nonneg (f:=fun i=>(d i-r)^2) (fun i=>sq_nonneg _)
  have sm:=q.mono (fun i=>mul_le_mul_of_nonneg_right (gd i) (g0 i))
  have exp (i:I):(d i-r)*g i=d i*g i-r*g i := by ring
  simp only [exp,Law.sub,Law.scale] at h
  simp only [←sq] at sm
  exact h.trans (mul_le_mul_of_nonneg_left sm v)

end CheapDiscount
#print axioms CheapDiscount.finite_cs
#print axioms CheapDiscount.variance_bound
#print axioms CheapDiscount.lower_shortfall
#print axioms CheapDiscount.weighted_defect_square

