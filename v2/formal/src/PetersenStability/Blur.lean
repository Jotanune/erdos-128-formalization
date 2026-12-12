import PetersenStability.Sizes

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


def anti (a : Angle) (u : V) :=
  av (c.weight a) (fun v=>dist G X x (plus u) (flip (plus v)))
def direct (a : Angle) (u : V) :=
  av (c.weight a) (fun v=>dist G X x (plus u) (plus v))
def blur (a : Angle) := av (c.weight a) (c.anti (flip a))

include p

theorem anti_bound (a : Angle) (u : V) :
    c.anti a u ≤ c.mass a-weightedDegree G (c.weight a) u+lost G X Y x u := by
  let f v:=dist G X x (plus u) (flip (plus v))
  let s:=neighborSites G u
  have E (v : V) : f v≤1-ind s v+ind s v*f v := by
    by_cases h : v∈s
    · simp [ind_in h]
    rw [ind_out h,zero_mul,sub_zero,add_zero]
    exact p.d1 _ _
  have K:=av_mono (c.weight_nn p a) E
  rw [av_add,av_sub,av_const (c.weight_mass a),mul_one] at K
  have m : av (c.weight a) (ind s)=weightedDegree G (c.weight a) u :=
    hit_mass G (c.weight a) u
  rw [m] at K
  have h := av_mask p.d.right (c.zone a)
    (fun v=>mul_nonneg (ind_nn s v) (show 0≤f v from p.d0 _ _))
  unfold anti lost side
  rw [av_ind]
  exact K.trans (add_le_add le_rfl h)

theorem blur_bound (a : Angle) : c.blur a ≤ c.gap a+c.localLoss a := by
  have H := av_mono (c.weight_nn p a) (c.anti_bound p (flip a))
  rw [av_add,av_sub,av_const (c.weight_mass a),←c.across_eq] at H
  exact H

theorem blur_total : ∑ i,c.blur (plus i) ≤5420*ε := by
  have H:=sum_le_sum (s:=univ) (fun i _=>c.blur_bound p (plus i))
  rw [sum_add_distrib] at H
  have K : (∑ i,c.localLoss (plus i))≤70*ε := (c.plus_charge p p.lost_nn).trans p.lost_avg
  linarith only [H,K,c.gap_total p]

theorem pick (a : Angle) : ∃u∈c.zone a, c.mass a*c.anti (flip a) u ≤ c.blur a := by
  have pos : 0<vol Y (c.zone a) := lt_of_lt_of_le (by norm_num) (c.zone_lower p a)
  obtain ⟨v,hv,-⟩:=vol_exists pos
  let s := univ.filter (fun v=>v∈c.zone a)
  have vs : v∈s := mem_filter.mpr ⟨mem_univ _,hv⟩
  obtain ⟨u,hu,h⟩ := exists_min_image s (c.anti (flip a)) ⟨v,vs⟩
  refine ⟨u,(mem_filter.mp hu).2,?_⟩
  have H:=on_le (s:=c.zone a) p.d.right (fun v hv=>h v (mem_filter.mpr ⟨mem_univ _,hv⟩))
  rw [av_const (vol_eq Y _)] at H
  exact H

theorem bridge (a : Angle) (u : V) :
    c.mass (flip a)*c.direct a u ≤ c.mass a*c.anti (flip a) u + c.blur a := by
  have E (v : V) : c.mass (flip a)*dist G X x (plus u) (plus v) ≤
      c.anti (flip a) u+c.anti (flip a) v := by
    have H := av_mono (c.weight_nn p (flip a))
      (fun z=>p.tri (plus u) (flip (plus z)) (plus v))
    rw [av_const (c.weight_mass _),av_add] at H
    simpa only [dist_symm G X x (flip (plus _)) (plus v),anti] using H
  have H := av_mono (c.weight_nn p a) E
  rw [av_mul,av_add,av_const (c.weight_mass a)] at H
  exact H

theorem representative (a : Angle) : ∃u∈c.zone a,
    89/1000*(c.direct a u + c.anti (flip a) u) ≤ 3*c.blur a := by
  obtain ⟨u,hu,h⟩:=c.pick p a
  refine ⟨u,hu,?_⟩
  have d : 0≤c.direct a u := av_nn (c.weight_nn p a) (fun _=>p.d0 _ _)
  have e : 0≤c.anti (flip a) u := av_nn (c.weight_nn p _) (fun _=>p.d0 _ _)
  linarith only [h,c.bridge p a u,mul_le_mul_of_nonneg_right (c.zone_lower p (flip a)) d,
    mul_le_mul_of_nonneg_right (c.zone_lower p a) e]

end Centers


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Centers.blur_total
#print axioms L128.PetersenStability.Centers.representative

