import PetersenStability.Charge

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


namespace Centers

variable (c : Centers G X Y x) (p : Near G w X Y ε x y)


def deficit (a : Angle) := max (1/10-c.mass a) 0
def gap (a : Angle) := c.mass a*c.mass (flip a)-c.across a
def errL (a : Angle) := av (c.weight a) (fun u=>|weightedDegree G Y u-1/10|)

theorem gap_flip (a : Angle) : c.gap (flip a)=c.gap a := by
  unfold gap
  rw [flip_flip,c.across_flip,mul_comm]

include p

theorem errL_total : ∑ a,c.errL a ≤10000*ε :=
  (c.charge p (fun v=>abs_nonneg (weightedDegree G Y v-1/10))).trans p.degree_bound

theorem gap_nn (a : Angle) : 0≤c.gap a := sub_nonneg.mpr (interaction_cap G
  (c.weight_nn p a) (c.weight_nn p (flip a)) (c.weight_mass a) (c.weight_mass (flip a)))

theorem short (a : Angle) : 89/1000*c.deficit (flip a) ≤ c.errL a+c.missed a := by
  unfold deficit
  rcases le_total (1/10) (c.mass (flip a)) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
    exact add_nonneg (av_nn (c.weight_nn p a) (fun _=>abs_nonneg _)) (c.missed_nn p a)
  rw [max_eq_left (sub_nonneg.mpr h)]
  have H := av_mono (c.weight_nn p a) (row_lower (G:=G) (Y:=Y))
  rw [av_sub,av_const (c.weight_mass a)] at H
  have K := c.gap_nn p a
  unfold gap at K
  unfold missed errL
  linarith only [H,K,mul_le_mul_of_nonneg_right (c.zone_lower p a) (sub_nonneg.mpr h)]

theorem short_total : ∑ a,c.deficit a≤172000*ε := by
  have H := sum_le_sum (s:=univ) (fun a _=>c.short p a)
  rw [←mul_sum,flip_sum c.deficit,sum_add_distrib] at H
  linarith only [H,c.errL_total p,c.missed_total p,p.ep]

theorem mass_upper : ∑ a,c.mass a ≤ 3/5+35*ε := by
  linarith only [c.covered p,p.xy,p.bounds.left,vol_nn p.d.right c.rest]

theorem mass_error : ∑ a,|c.mass a-1/10|≤350000*ε := by
  have e (a : Angle) : |c.mass a-1/10|=c.mass a-1/10+2*c.deficit a := by
    unfold deficit
    rcases le_total (c.mass a) (1/10) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  simp only [e,sum_add_distrib,sum_sub_distrib,angle_total,←mul_sum]
  linarith only [c.short_total p,c.mass_upper p,p.ep]

theorem each_error (a : Angle) : |c.mass a-1/10|≤350000*ε :=
  le_trans (single_le_sum (s:=univ) (f:=fun a=>|c.mass a-1/10|)
    (fun a _=>abs_nonneg _) (mem_univ a)) (c.mass_error p)

theorem pair_square (a : Angle) :
    c.mass a*c.mass (flip a) ≤ (c.mass a + c.mass (flip a))/10-1/100+ε := by
  have k := mul_le_mul (c.each_error p a) (c.each_error p (flip a)) (abs_nonneg _)
    (mul_nonneg (by norm_num) p.ep)
  rw [←abs_mul] at k
  linarith only [(abs_le.mp k).2,mul_le_mul_of_nonneg_right p.et p.ep,p.ep]

theorem gap_total : ∑ i,c.gap (plus i) ≤5350*ε := by
  have A:=sum_le_sum (s:=univ) (fun a _=>c.pair_square p a)
  rw [sum_add_distrib,sum_sub_distrib,←sum_div,sum_add_distrib,flip_sum c.mass,
      angle_total,angle_total] at A
  have B : (∑ a,c.gap a)=2*∑ i,c.gap (plus i) := by
    rw [both]
    simp only [c.gap_flip,two_mul]
  simp only [gap,sum_sub_distrib] at B ⊢
  linarith only [A,B,c.mass_upper p,c.across_total p,(abs_le.mp p.bounds.large_cost).1,p.ep]

end Centers


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Centers.mass_error
#print axioms L128.PetersenStability.Centers.gap_total

