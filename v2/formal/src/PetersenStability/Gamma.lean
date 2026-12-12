import PetersenStability.Signed

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def corr (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (u z : V) := dot G X u z/x
def gamma (G : SimpleGraph V) (X Y : V → ℝ) (x : ℝ) :=
  av Y (fun u=>av Y (fun z=>corr G X x u z^2))

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem drift_avg : av Y (fun u=>|drift G X u|) ≤ y*(14000*ε) := by
  simp only [p.drift_x,av_mul]
  linarith only [mul_le_mul_of_nonneg_left p.column_bound p.xp.le,
    mul_le_mul_of_nonneg_right p.order p.ep]

theorem gamma_coeff : 2*interaction G X Y-8*lowerT ε+19000*ε ≤ 167/500*(x*y) := by
  obtain ⟨-,a,-,b,-,-⟩ := p.bounds.narrow
  have hh := mul_le_mul a b p.yp.le (by norm_num)
  unfold lowerT
  linarith only [hh,p.high_m,mul_le_mul_of_nonneg_right p.domain.2.le p.ep,p.et]

theorem gamma_unscaled :
    av Y (fun u=>av Y (fun z=>dot G X u z^2)) ≤ 167/500*(x*y)^2 := by
  have H := av_mono p.d.right p.prod_avg
  rw [av_add,av_const p.d.second,av_mul] at H
  linarith only [H,mul_le_mul_of_nonneg_left p.drift_avg p.xp.le,
    mul_le_mul_of_nonneg_left p.gamma_coeff (mul_nonneg p.xp.le p.yp.le)]

theorem gamma_bound : gamma G X Y x ≤ 167/500*y^2 := by
  have E : x^2*gamma G X Y x=av Y (fun u=>av Y (fun z=>dot G X u z^2)) := by
    unfold gamma corr
    rw [←av_mul]
    congr 1
    funext u
    rw [←av_mul]
    congr 1
    funext z
    have := p.xp
    field_simp
  apply (mul_le_mul_left (pow_pos p.xp 2)).mp
  linarith only [E,p.gamma_unscaled]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.gamma_unscaled
#print axioms L128.PetersenStability.Near.gamma_bound

