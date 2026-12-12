import PetersenCurve.Force

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def η : ℝ := 2/100000000000000
def lowerT (ε : ℝ) := 1/50-ε
def upperI (ε : ℝ) := 3/100+ε

/-- Scalar consequences of the two trace inequalities. No division by the sign-changing
    distance of the cut mass from the critical value is involved. -/
structure Bounds (ε x y h T I B S e d q j : ℝ) : Prop where
  ep : 0 ≤ ε
  eu : ε ≤ 2/100000000000000
  H : h=1/2-x
  Y : y=1-x
  L : T=1/50-ε
  U : I=3/100+ε
  xl : 3/8<x
  xu : x<1/2
  B0 : x^2*B=8*T*h^2
  S0 : x*S=T*y
  e0 : x*e=x*I+x^2*h/2-T
  price : B*d≤j-S
  cap : q+j≤I
  qn : 0≤q
  floor : T≤q+x*h/2
  link : 0≤(h*x-B)*d+y*e

namespace Bounds

variable (b : Bounds ε x y h T I B S e d q j)
include b

theorem xp : 0<x := by linarith only [b.xl]
theorem yp : 0<y := by linarith only [b.Y,b.xu]
theorem hp : 0<h := by linarith only [b.H,b.xu]
theorem tp : 0<T := by linarith only [b.L,b.eu]

theorem bp : 0<B := by
  apply (mul_pos_iff_of_pos_left (pow_pos b.xp 2)).mp
  rw [b.B0]
  have := b.tp
  have := b.hp
  positivity

theorem gap : 0<h*x-B := by
  have xh : h<1/8 := by linarith only [b.H,b.xl]
  have bx : 8*T*h < 1/50 := by
    linarith only [mul_lt_mul_of_pos_left xh b.tp,b.L,b.ep]
  have xx := pow_lt_pow_left₀ b.xl (by norm_num) (by decide : (3:ℕ)≠0)
  have he := mul_pos b.hp (show 0<x^3-8*T*h by linarith only [bx,xx])
  apply (mul_pos_iff_of_pos_left (pow_pos b.xp 2)).mp
  linarith only [he,b.B0]

theorem signed : j-S≤e ∧ 0≤e := by
  have ex : x*(j-S)≤x*e := by
    linarith only [b.e0,b.S0,
      mul_le_mul_of_nonneg_left b.cap b.xp.le,mul_le_mul_of_nonneg_left b.floor b.xp.le,
      show T*y=T*(1-x) from congrArg (fun y=>T*y) b.Y]
  have lo := (mul_le_mul_left b.xp).mp ex
  refine ⟨lo,le_of_not_gt ?_⟩
  intro he
  have hd : d<0 := (mul_lt_mul_left b.bp).mp (by rw [mul_zero]; exact lt_of_le_of_lt (b.price.trans lo) he)
  exact not_lt.mpr b.link (add_neg (mul_neg_of_pos_of_neg b.gap hd) (mul_neg_of_pos_of_neg b.yp he))

theorem diff : x*(I-S)=(x-2/5)/20+ε := by
  rw [mul_sub,b.S0,b.Y,b.U,b.L]
  ring

theorem factor : x*e=(x-2/5)*((1+x)/10-x^2)/2+(1+x)*ε := by
  rw [b.e0,b.H,b.U,b.L]
  ring

theorem merged : 0 ≤ (h*x-B)*(I-S)+B*y*e := by
  have f := mul_le_mul_of_nonneg_left (b.price.trans
    (show j-S≤I-S by linarith only [b.cap,b.qn])) b.gap.le
  linarith only [f,mul_nonneg b.bp.le b.link]

theorem expand :
    x*((h*x-B)*(I-S)+B*y*e)=
    (x-2/5)*(h*x/20-B*x^2*(y+1/10)/2)+ε*x*(h-B*x) := by
  rw [show x*((h*x-B)*(I-S)+B*y*e)=(h*x-B)*(x*(I-S))+B*y*(x*e) by ring,
    b.diff,b.factor,b.Y,b.H]
  ring

end Bounds

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Bounds.signed
#print axioms L128.PetersenStability.Bounds.expand

