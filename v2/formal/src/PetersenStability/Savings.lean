import PetersenStability.Pin

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

namespace Bounds

variable (b : Bounds ε x y h T I B S e d q j)
include b

theorem low_d : -110*ε≤d := by
  by_contra! hsmall
  have hn : d≤0 := by linarith only [hsmall,b.ep]
  have z := mul_le_mul_of_nonpos_right b.slopes.2.2 hn
  have yy := mul_le_mul_of_nonneg_right b.narrow.2.2.2.1 b.signed.2
  linarith only [b.link,yy,b.e_small,z,b.ep,hsmall]

theorem low_fee : -(6/5)*ε≤j-S := by
  linarith only [mul_le_mul_of_nonneg_left b.low_d b.bp.le,
    mul_le_mul_of_nonneg_right b.slopes.2.1 b.ep,b.price,b.ep]

theorem high_d {z : ℝ} (hz : B*z≤j-S) : z≤520*ε := by
  apply (mul_le_mul_left b.bp).mp
  linarith only [hz,b.signed.1,b.e_small,mul_le_mul_of_nonneg_right b.slopes.1 b.ep,b.ep]

theorem low_S : 3/100-21*ε ≤ S := by
  apply (mul_le_mul_left b.xp).mp
  rw [b.S0,b.L,b.Y]
  linarith only [b.right,mul_le_mul_of_nonneg_right b.narrow.1 b.ep,b.ep]

theorem large_cost : |j-3/100| ≤ 23*ε := by
  rw [abs_le]
  constructor <;> linarith only [b.low_fee,b.low_S,b.U,b.cap,b.qn,b.ep]

theorem small_cost : q≤24*ε := by
  linarith only [(abs_le.mp b.large_cost).1,b.U,b.cap]

theorem excess : q-(T-x*h/2) ≤ 31/5*ε := by
  have he : e=I+x*h/2-T-S := by
    apply (mul_left_cancel₀ b.xp.ne')
    linarith only [b.e0,b.S0,show T*y=T*(1-x) from congrArg (fun y=>T*y) b.Y]
  linarith only [he,b.e_small,b.low_fee,b.cap]

theorem residual : x*h*(1/2-160*ε)≤T-q := by
  have hx : 39/1000≤x*h := by
    obtain ⟨a,-,-,-,u,-⟩ := b.narrow
    linarith only [mul_le_mul a u (by norm_num) b.xp.le]
  linarith only [mul_le_mul_of_nonneg_right hx b.ep,b.excess,b.ep]

end Bounds

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Bounds.low_d
#print axioms L128.PetersenStability.Bounds.high_d
#print axioms L128.PetersenStability.Bounds.large_cost
#print axioms L128.PetersenStability.Bounds.small_cost
#print axioms L128.PetersenStability.Bounds.excess
#print axioms L128.PetersenStability.Bounds.residual

