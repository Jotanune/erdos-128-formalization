import PetersenStability.Cover

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem ordered_self (G : SimpleGraph V) (Y : V → ℝ) :
    av Y (weightedDegree G Y)=2*energy G Y := by
  unfold av weightedDegree energy
  rw [mul_div_cancel₀ _ (show (2:ℝ)≠0 by norm_num)]
  refine sum_congr rfl ?_
  intro u _
  rw [mul_sum]
  exact sum_congr rfl fun v _=>by split_ifs <;> simp

namespace Centers

variable (c : Centers G X Y x) (p : Near G w X Y ε x y)


def across (a : Angle) := interaction G (c.weight a) (c.weight (flip a))
def missed (a : Angle) := av (c.weight a) (weightedDegree G Y)-c.across a
def remaining (a : Angle) := av (c.weight a) (weightedDegree G (restricted Y c.rest))
def localLoss (a : Angle) := av (c.weight a) (lost G X Y x)

theorem across_eq (a : Angle) : c.across a=
    av (c.weight a) (weightedDegree G (c.weight (flip a))) := (Near.mean G _ _).symm

theorem across_flip (a : Angle) : c.across (flip a)=c.across a := by
  unfold across
  rw [flip_flip,interaction_symm]

include p

theorem far_bound {u : V} {a : Angle} (hu : u∈c.zone a) :
    weightedDegree G Y u≤weightedDegree G (c.weight (flip a)) u+
      weightedDegree G (restricted Y c.rest) u+25*lost G X Y x u := by
  have E (v : V) : (1:ℝ)≤ ind (c.zone (flip a)) v+ind c.rest v+
      25*dist G X x (plus u) (flip (plus v)) := by
    have d := p.d0 (plus u) (flip (plus v))
    by_cases h : v∈c.zone (flip a)
    · rw [ind_in h]
      linarith only [d,ind_nn c.rest v]
    rw [ind_out h]
    by_cases g : v∈c.rest
    · rw [ind_in g];linarith only [d]
    rw [ind_out g]
    have K : ∃b,v∈c.zone b := by by_contra! e;exact g e
    obtain ⟨b,hb⟩:=K
    linarith only [c.far p hu hb (show b≠flip a from fun he=>h (he ▸ hb))]
  have hn := neigh_split p.tf p.d.right p.d.second u
  have K := av_mono hn.left E
  rw [av_const hn.massA,mul_one,av_add,av_add,av_mul,adj_mass,adj_mass] at K
  exact K

theorem missed_upper (a : Angle) : c.missed a≤c.remaining a+25*c.localLoss a := by
  have h:=on_le (s:=c.zone a) p.d.right (fun _ hu=>c.far_bound p hu)
  rw [av_add,av_add,av_mul] at h
  unfold missed remaining localLoss
  rw [c.across_eq]
  unfold weight at *
  linarith only [h]

theorem missed_nn (a : Angle) : 0≤c.missed a := by
  rw [missed,c.across_eq]
  apply sub_nonneg.mpr
  apply av_mono (c.weight_nn p a)
  intro v
  unfold weightedDegree
  apply sum_le_sum
  intro u _
  split_ifs
  · exact set_le p.d.right _ _
  exact le_rfl

theorem remaining_total : ∑ a,c.remaining a ≤3501*ε := by
  apply le_trans (c.charge p (deg_nn G (set_nn p.d.right c.rest)))
  rw [Near.mean,interaction_symm,←Near.mean]
  exact c.residual_cost p

theorem local_total : ∑ a,c.localLoss a ≤70*ε := (c.charge p p.lost_nn).trans p.lost_avg

theorem missed_total : ∑ a,c.missed a ≤5251*ε := by
  have H := sum_le_sum (s:=univ) (fun a _=>c.missed_upper p a)
  rw [sum_add_distrib,←mul_sum] at H
  linarith only [H,c.remaining_total p,c.local_total p]

theorem across_total : 2*energy G Y≤(∑ a,c.across a)+8752*ε := by
  have h := c.split p (weightedDegree G Y)
  rw [ordered_self] at h
  have k := c.missed_total p
  simp only [missed,sum_sub_distrib] at k
  have g := c.residual_cost p
  unfold outsideCost at g
  linarith only [h,k,g]

end Centers


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Centers.missed_total
#print axioms L128.PetersenStability.Centers.across_total

