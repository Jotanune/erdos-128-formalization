import PetersenStability.Distance

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def lost (G : SimpleGraph V) (X Y : V → ℝ) (x : ℝ) (u : V) :=
  av (side G Y u) (fun v=>dist G X x (plus u) (flip (plus v)))

theorem residual_sum (tf : TriangleFree G) (Y : V → ℝ) (i : V) :
    av Y (fun u=>av (side G Y u) (fun z=>differ G (plus u) (flip (plus z)) i)) =
      2*loss G Y i := by
  unfold loss energy av
  rw [mul_div_cancel₀ _ (show (2:ℝ)≠0 by norm_num)]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  have E := fun (a : G.Adj i u) (b : G.Adj u z) (c : G.Adj i z) => tf i u z a b c.symm
  by_cases b : G.Adj u z
  · by_cases a : G.Adj i u
    · have k : ¬G.Adj i z := E a b
      norm_num [side,restricted,outside,neighborSites,differ,signAt,plus,flip,bit,a,b,k]
    by_cases c : G.Adj i z <;>
      norm_num [side,restricted,outside,neighborSites,differ,signAt,plus,flip,bit,a,b,c]
  simp [side,restricted,neighborSites,b]

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem lost_nn (u : V) : 0≤lost G X Y x u :=
  av_nn (neigh_split p.tf p.d.right p.d.second u).left (fun _=>p.d0 _ _)

theorem lost_at (u : V) :
    x*lost G X Y x u = av X (fun i=>av (side G Y u)
       (fun z=>differ G (plus u) (flip (plus z)) i)) := by
  rw [lost,←av_mul]
  simp only [dist,mul_div_cancel₀ _ p.xp.ne']
  exact av_comm _ _ (fun z i=>differ G (plus u) (flip (plus z)) i)

theorem lost_avg : av Y (lost G X Y x) ≤ 70*ε := by
  apply (mul_le_mul_left p.xp).mp
  rw [←av_mul]
  simp only [p.lost_at]
  rw [av_comm Y X]
  simp only [residual_sum p.tf]
  rw [av_mul]
  linarith only [p.loss_avg]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.residual_sum
#print axioms L128.PetersenStability.Near.lost_avg

