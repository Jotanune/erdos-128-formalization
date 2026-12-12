import PetersenStability.Mass

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def good (G : SimpleGraph V) (X Y : V → ℝ) (x : ℝ) : Set V :=
  {u | 19/200 ≤ weightedDegree G Y u ∧ lost G X Y x u≤1/40000}

def ball (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (c : Site V) (r : ℝ) : Set V :=
  {u | dist G X x c (plus u) ≤ r}

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem bad : vol Y (good G X Y x)ᶜ≤5000000*ε := by
  have H (i : V) : ind (good G X Y x)ᶜ i ≤
      200*|weightedDegree G Y i-1/10|+40000*lost G X Y x i := by
    by_cases h : i ∈ good G X Y x
    · rw [ind_out (show i ∉ (good G X Y x)ᶜ from not_not.mpr h)]
      linarith only [p.lost_nn i,abs_nonneg (weightedDegree G Y i-1/10)]
    rw [ind_in (show i ∈ (good G X Y x)ᶜ from h)]
    simp only [good,Set.mem_setOf,not_and] at h
    rcases lt_or_ge (weightedDegree G Y i) (19/200) with a|a
    · linarith only [a,p.lost_nn i,neg_le_abs (weightedDegree G Y i-1/10)]
    linarith only [lt_of_not_ge (h a),abs_nonneg (weightedDegree G Y i-1/10)]
  have he := av_mono p.d.right H
  rw [av_add,av_mul,av_mul] at he
  unfold vol
  linarith only [he,p.degree_bound,p.lost_avg,p.ep]

theorem many : 599/1000 ≤ vol Y (good G X Y x) := by
  have a := p.bad
  rw [vol_neg p.d.second] at a
  linarith only [a,p.bounds.narrow.2.2.1,p.et]

theorem anti_ball {u : V} (hu : u ∈ good G X Y x) :
    9/100≤vol Y (ball G X x (flip (plus u)) (1/200)) := by
  let s := ball G X x (flip (plus u)) (1/200)
  have H (v : V) : (1:ℝ)≤ ind s v+200*dist G X x (plus u) (flip (plus v)) := by
    by_cases h : v∈s
    · rw [ind_in h]
      linarith only [p.d0 (plus u) (flip (plus v))]
    rw [ind_out h]
    have h' : 1/200<dist G X x (flip (plus u)) (plus v) := lt_of_not_ge h
    rw [p.rev] at h'
    rw [p.inv]
    linarith only [h']
  have d := neigh_split p.tf p.d.right p.d.second u
  have E := av_mono d.left (g:=fun _=>1) H
  rw [av_const d.massA,av_add,av_mul] at E
  have hh : av (side G Y u) (ind s) ≤ vol Y s :=
    av_mask p.d.right (neighborSites G u) (ind_nn s)
  change 19/200 ≤ weightedDegree G Y u ∧ av (side G Y u) _≤1/40000 at hu
  change _ ≤ vol Y s
  linarith only [hu.1,hu.2,E,hh]

theorem retain {s : Set V} (h : 9/100 ≤vol Y s) :
    89/1000≤vol Y (good G X Y x ∩ s) := by
  have H (i : V) : ind s i ≤ ind (good G X Y x ∩ s) i+ind (good G X Y x)ᶜ i := by
    by_cases u : i∈good G X Y x
    · simp [ind,u]
    simp [ind,u]
    split_ifs <;> norm_num
  have c := av_mono p.d.right H
  rw [av_add] at c
  unfold vol at *
  have a := p.bad
  unfold vol at a
  linarith only [c,h,a,p.et]

theorem both_balls {u : V} (hu : u ∈ good G X Y x) :
    89/1000 ≤ vol Y (good G X Y x ∩ ball G X x (plus u) (1/100)) ∧
    89/1000 ≤ vol Y (good G X Y x ∩ ball G X x (flip (plus u)) (1/100)) := by
  have a := p.anti_ball hu
  obtain ⟨v,⟨hv,huv⟩,-⟩ := vol_exists ((by norm_num : (0:ℝ)<89/1000).trans_le (p.retain a))
  have b := p.anti_ball hv
  refine ⟨p.retain (b.trans (vol_mono p.d.right ?_)),p.retain (a.trans (vol_mono p.d.right ?_))⟩
  · intro z hz
    change dist G X x (flip (plus u)) (plus v)≤1/200 at huv
    change dist G X x (flip (plus v)) (plus z)≤1/200 at hz
    change dist G X x (plus u) (plus z)≤1/100
    rw [p.rev] at huv
    have H := p.tri (plus u) (flip (plus v)) (plus z)
    rw [p.inv] at H
    linarith only [huv,hz,H]
  intro z hz
  exact le_trans hz (by norm_num : (1:ℝ)/200≤1/100)

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.bad
#print axioms L128.PetersenStability.Near.anti_ball
#print axioms L128.PetersenStability.Near.both_balls

