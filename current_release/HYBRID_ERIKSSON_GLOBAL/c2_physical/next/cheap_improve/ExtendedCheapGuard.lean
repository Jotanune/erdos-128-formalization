import VarianceAndTail
namespace CheapDiscount
open CheapCutTwoRoots
variable {I : Type} [Fintype I]

/-- At small shore mass the internal-purchase moment excludes a negative shift.
This version requires no hypothesis that the cut costs at most 1/25. -/
theorem small_shore_moment (q : Law I) (d e : I → ℝ) {μ t K σ : ℝ} (tpos : 0<t)
    (kpos : 0≤K) (sneg : σ<0) (mean : q.E d=2*μ) (mom : q.E e=q.E (fun v=>d v^2))
    (low : ∀ v,d v≤t → e v≤μ-K*(1-d v)^2)
    (high : ∀ v,t<d v → e v≤(2*μ+σ)*d v)
    (neg : -(3+4*K)*μ^2+(1+3*K)*μ-K<0) : False := by
  let N:=-(3+4*K)*μ^2+(1+3*K)*μ-K
  let U:=max (N/(1+K)) (σ*t)
  have kp:0<1+K:=by linarith
  have un:U<0:=max_lt (div_neg_of_neg_of_pos neg kp) (mul_neg_of_neg_of_pos sneg tpos)
  have bound v:e v-d v^2+(2*μ)*(d v-2*μ)≤U:=by
    rcases le_or_gt (d v) t with l|h
    · apply le_trans _ (le_max_left _ _)
      apply (le_div_iff₀ kp).mpr
      dsimp only [N]
      nlinarith only [mul_le_mul_of_nonneg_right (low v l) kp.le,sq_nonneg ((1+K)*d v-(K+μ))]
    · apply le_trans _ (le_max_right _ _)
      nlinarith only [high v h,sq_nonneg (d v-2*μ),mul_le_mul_of_nonpos_left h.le sneg.le]
  have z:=q.mono bound
  simp only [Law.add,Law.sub,Law.scale,mean,mom,Law.const,sub_self,mul_zero,add_zero] at z
  linarith only [z,un]

theorem small_shore_discriminant {μ K : ℝ} (mh : μ≤9/94)
    (kl : 19/200≤K) :
    -(3+4*K)*μ^2+(1+3*K)*μ-K<0 := by
  let m:ℝ:=9/94
  have signs :0≤1+3*K-(3+4*K)*(μ+m):=by
    dsimp only [m]
    nlinarith only [mh,kl,mul_nonneg (sub_nonneg.mpr mh) (show 0≤3+4*K by linarith)]
  have monot := mul_nonneg (sub_nonneg.mpr mh) signs
  dsimp only [m] at monot
  nlinarith only [monot,kl]
end CheapDiscount
#print axioms CheapDiscount.small_shore_moment
#print axioms CheapDiscount.small_shore_discriminant

