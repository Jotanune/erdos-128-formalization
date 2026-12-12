import PetersenStability.Loss

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def tiny (G : SimpleGraph V) (Y : V → ℝ) (i : V) : ℝ :=
  if weightedDegree G Y i<1/5 then 1 else 0

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem tiny_mass : av X (tiny G Y)≤x*(6400*ε) := by
  have H (i : V) : 99/1000*tiny G Y i≤y/2+520*ε-weightedDegree G Y i := by
    unfold tiny
    split_ifs with hs
    · linarith only [hs,p.bounds.narrow.2.2.1,p.ep]
    linarith only [p.trace_bound i]
  have F := av_mono p.d.left H
  rw [av_mul,av_sub,av_const p.d.first,mean] at F
  linarith only [F,p.low_m,mul_nonneg p.xp.le p.ep]

theorem bias_le : 0≤ bias x ε ∧ bias x ε≤51*ε := by
  unfold bias
  refine ⟨div_nonneg (by have := p.ep; positivity) p.hp.le,(div_le_iff₀ p.hp).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_right p.bounds.narrow.2.2.2.2.1 p.ep,p.ep]

theorem incline_le : 0≤ incline x y (lowerT ε) ∧ incline x y (lowerT ε)≤16/100 := by
  have := p.tp
  have := p.yp
  unfold incline
  refine ⟨by positivity,(div_le_iff₀ (pow_pos p.xp 2)).mpr ?_⟩
  have b : lowerT ε≤1/50 := by unfold lowerT;linarith only [p.ep]
  linarith only [pow_le_pow_left₀ (by norm_num) p.bounds.narrow.1 2,
    mul_le_mul_of_nonneg_right b p.yp.le,p.bounds.narrow.2.2.2.1]

theorem loss_avg : av X (loss G Y)≤x*(35*ε) := by
  have H := av_mono p.d.left p.upper_loss
  rw [av_sub,av_mul,av_mul,av_sub,av_sub,av_const p.d.first,av_const p.d.first,mean] at H
  have n : x*y-interaction G X Y≤x*(301/1000) := by
    linarith only [p.low_m,mul_le_mul_of_nonneg_left
      (show y/2+110*ε≤301/1000 by linarith only [p.bounds.narrow.2.2.2.1,p.et]) p.xp.le]
  have m : -(110*ε)*x ≤ interaction G X Y-x*(y/2) := by linarith only [p.low_m]
  have pp := mul_nonneg p.xp.le p.ep
  have U := mul_le_mul_of_nonneg_left n p.bias_le.1
  have L := mul_le_mul_of_nonneg_left m p.incline_le.1
  linarith only [H,U,L,mul_le_mul_of_nonneg_right p.bias_le.2 p.xp.le,
    mul_le_mul_of_nonneg_right p.incline_le.2 pp,pp]

theorem bound_a (i : V) : weightedDegree G Y i ≤ 301/1000 := by
  linarith only [p.trace_bound i,p.et,p.bounds.narrow.2.2.2.1]

theorem rest (i : V) : 298/1000≤y-weightedDegree G Y i := by
  linarith only [p.bound_a i,p.bounds.narrow.2.2.1]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.tiny_mass
#print axioms L128.PetersenStability.Near.loss_avg

