import Paths.Residual
import Paths.Sylvester

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


structure Band (r t : ℝ) : Prop where
  lower : 11/50 ≤ r
  upper : r ≤ 2/5
  lo : 61/100 ≤ t
  hi : t ≤ 2
  at_r : val t α=r*val t β

namespace Band
variable {r t : ℝ} (h : Band r t)
include h
theorem pos : 0<t := by linarith only [h.lo]
theorem apos : 0 < val t α := by
  rw [alpha_val]
  unfold Paths.A
  have:=h.pos
  positivity
theorem bpos : 0 < val t β := by
  rw [beta_val]
  unfold Paths.Bden
  have:=h.pos
  positivity
theorem ppos : 0 < val t π := by
  simp only [π,eval_mul,eval_plus,num2,eval_X]
  have:=h.pos
  positivity
theorem hpos : 0 < val t H := Wide.height h.lo h.hi
theorem qpos : 0 < val t q - 12*val t π := by
  simpa only [eval_sub,eval_mul,num12] using Wide.excess h.lo h.hi
theorem qp : 0 < val t q := by linarith only [h.qpos,h.ppos]
theorem mp : 0 < val t scale := Wide.gain h.lo h.hi

theorem floor : 1 ≤ t^2+t := by
  have hu := mul_le_mul_of_nonneg_right h.upper h.bpos.le
  rw [←h.at_r,alpha_val,beta_val] at hu
  unfold Paths.A Paths.Bden at hu
  have hh : 0 ≤ (2*t+5)*(t^2+t-1) := by linarith only [hu]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith only [h.lo]))
theorem narrow (hr : 1/4 ≤ r) : t ≤ 313/200 := by
  have hl := mul_le_mul_of_nonneg_right hr h.bpos.le
  rw [←h.at_r,alpha_val,beta_val] at hl
  unfold Paths.A Paths.Bden at hl
  by_contra! hgt
  let c : ℝ := 313/200
  have ht : 0 < t-c := sub_pos.mpr hgt
  have hh : 0 < (t-c)*(t^2+t*c+c^2+2*(t+c)-3) := by
    refine mul_pos ht ?_
    have htc : 0 ≤ t*c := mul_nonneg h.pos.le (by unfold c;norm_num)
    unfold c at *
    nlinarith only [sq_nonneg t,htc,hgt]
  unfold c at hh
  linarith only [hl,hh]
end Band

def form (b : Bool) (t : ℝ) (i : ι) :=
  Kernel.Q₃ (val t (L b)) (val t (Y b)) (val t (Z b))
    (val t (D b)) (val t (E b)) (val t (F b))
    (K.d i-K.r) (K.d i^2-K.r^2) (K.e i-K.r^2)

theorem centered {t : ℝ} (b : Bool) (h : Band K.r t) :
    K.av (form K b t) = val t α * val t β^3 * residual K (setup b) t := by
  unfold form
  rw [K.quadratic3]
  have hc := (cancelled K b t).2
  simp only [missing,L,Y,Z,D,E,F,leading,sumlow,eval_sub,eval_plus,eval_mul,eval_pow,num2,h.at_r] at hc ⊢
  unfold residual Kernel.V
  linear_combination -K.r^2*hc

theorem remainder_nn {b : Bool} {t : ℝ} (h : Band K.r t) (hu : Use b t) :
    0 ≤ residual K (setup b) t := by
  have hp : 0 ≤ K.av (form K b t) :=
    K.av_nonneg fun _=>(form_property (signs hu) _ _ _).1
  rw [centered K b h] at hp
  exact nonneg_of_mul_nonneg_right hp (mul_pos h.apos (pow_pos h.bpos 3))

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.Band.narrow
#print axioms L128.Paths.Plan.centered
#print axioms L128.Paths.Plan.remainder_nn
