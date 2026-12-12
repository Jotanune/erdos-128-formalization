import PetersenStability.Columns

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

theorem variance_id (g : V → ℝ) (hy : ∑ v,Y v=y) :
    av Y (fun i=>(g i-1/2)^2)=av Y (fun i=>g i*g i)-av Y g+y*(1/4) := by
  rw [←av_const hy,←av_sub,←av_add]
  congr 1
  funext i
  ring

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem mean_cap : interaction G X Y/x≤y/2+520*ε := by
  exact (div_le_iff₀ p.xp).mpr (by linarith only [p.high_m])

theorem gain : y/4-309*ε ≤ base ε*(y/2-520*ε) := by
  unfold base
  linarith only [sq_nonneg ε,p.ep,mul_le_mul_of_nonneg_right p.bounds.narrow.2.2.2.1 p.ep]

theorem variance :
    av Y (fun i=>(column G X x i-1/2)^2) ≤ 350*ε := by
  have H := av_mono p.d.left p.residual_price
  rw [fubini G X Y _ p.xp,av_add,av_sub,av_const p.d.first,
    av_mul,av_mul,av_sub,mean,av_const p.d.first,mul_div_cancel₀ _ p.xp.ne'] at H
  have a : x*(y/4-309*ε)≤ base ε*(x*y-interaction G X Y) := by
    linarith only [mul_le_mul_of_nonneg_left p.gain p.xp.le,
      mul_le_mul_of_nonneg_left p.high_m p.bp]
  apply (mul_le_mul_left p.xp).mp
  rw [variance_id _ p.d.second,mul_add,mul_sub,col_interaction _ _ _ p.xp]
  linarith only [H,a,p.loss_avg,mul_nonneg p.xp.le p.ep]

theorem relative_error (i : V) :
    av (side G Y i) (fun j=>column G X x j-base ε)≤620*ε+17/20*loss G Y i := by
  have m := neigh_split p.tf p.d.right p.d.second i
  rw [av_sub,av_const m.massA]
  have h := p.residual_price i
  unfold base at h ⊢
  linarith only [h,p.mean_cap,mul_le_mul_of_nonneg_right p.bounds.narrow.2.2.2.1 p.ep,p.ep]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.variance
#print axioms L128.PetersenStability.Near.relative_error

