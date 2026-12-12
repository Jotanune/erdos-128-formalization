import PetersenStability.Six

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem adj_mass (G : SimpleGraph V) (Y : V → ℝ) (s : Set V) (u : V) :
    av (side G Y u) (ind s)=weightedDegree G (restricted Y s) u := by
  apply sum_congr rfl
  intro i _
  by_cases a : G.Adj u i <;> by_cases b : i∈s <;>
    simp [ind,side,restricted,neighborSites,a,b]

theorem deg_cap (G : SimpleGraph V) {Y : V → ℝ} (h : ∀ i,0≤Y i) (s : Set V) (u : V) :
    weightedDegree G (restricted Y s) u ≤ vol Y s := by
  rw [←vol_eq]
  unfold weightedDegree
  apply sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  exact set_nn h s i

theorem deg_nn (G : SimpleGraph V) {Y : V → ℝ} (h : ∀ i,0≤Y i) (u : V) :
    0≤weightedDegree G Y u :=
  by
    unfold weightedDegree
    apply sum_nonneg
    intro i _
    split_ifs
    · exact h i
    exact le_rfl

namespace Centers

variable (c : Centers G X Y x) (p : Near G w X Y ε x y)


def outsideCost := av (restricted Y c.rest) (weightedDegree G Y)

include p

theorem row_upper {u : V} (hu : u∈c.rest) :
    weightedDegree G Y u ≤ 50*lost G X Y x u+5000000*ε := by
  have E (v : V) : (1:ℝ)≤50*dist G X x (plus u) (flip (plus v))+ind (good G X Y x)ᶜ v := by
    by_cases h : v∈good G X Y x
    · linarith only [c.rest_far p hu h,ind_nn (good G X Y x)ᶜ v]
    rw [ind_in (show v∈(good G X Y x)ᶜ from h)]
    linarith only [p.d0 (plus u) (flip (plus v))]
  have hn := neigh_split p.tf p.d.right p.d.second u
  have K := av_mono hn.left E
  rw [av_const hn.massA,mul_one,av_add,av_mul,adj_mass] at K
  exact K.trans (add_le_add le_rfl ((deg_cap G p.d.right _ _).trans p.bad))

omit p in
theorem row_lower (u : V) : 1/10-|weightedDegree G Y u-1/10|≤weightedDegree G Y u := by
  linarith only [neg_le_abs (weightedDegree G Y u-1/10)]

theorem residual_upper :
    c.outsideCost≤3500*ε+vol Y c.rest*(5000000*ε) := by
  have h := on_le (s:=c.rest) p.d.right (fun _ hu=>c.row_upper p hu)
  rw [av_add,av_mul,av_const (vol_eq Y c.rest)] at h
  unfold outsideCost
  linarith only [h,p.lost_avg,av_mask p.d.right c.rest p.lost_nn]

theorem residual_lower : vol Y c.rest/10-10000*ε≤c.outsideCost := by
  have h := on_le (s:=c.rest) p.d.right (fun u _=>row_lower (G:=G) (Y:=Y) u)
  rw [av_sub,av_const (vol_eq Y c.rest)] at h
  have k := av_mask p.d.right c.rest (fun v=>abs_nonneg (weightedDegree G Y v-1/10))
  unfold outsideCost
  linarith only [h,k,p.degree_bound]

theorem residual_mass : vol Y c.rest≤140000*ε := by
  have H := mul_le_mul_of_nonneg_left p.et (vol_nn p.d.right c.rest)
  linarith only [H,c.residual_upper p,c.residual_lower p,p.ep]

theorem residual_cost : c.outsideCost≤3501*ε := by
  have H := mul_le_mul_of_nonneg_left p.et (vol_nn p.d.right c.rest)
  linarith only [H,c.residual_upper p,c.residual_mass p,p.ep]

end Centers


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Centers.residual_mass
#print axioms L128.PetersenStability.Centers.residual_cost

