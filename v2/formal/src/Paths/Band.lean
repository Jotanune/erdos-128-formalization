import Paths.Physical

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


def reward (t : ℝ) (b : Bool) := val t (kb b)/val t β

def factor (t : ℝ) := val t α^4*val t β*val t q*val t scale

theorem target_eq {t : ℝ} (b : Bool) (h : Band K.r t) :
    target K (setup b) t = factor t *
    (curve t*K.x-(K.z-K.u+reward t b*K.V+K.J/100)) := by
  have he : curve t=(val t β-2*val t α)*val t σ/(val t α*val t β) := by
    simp only [curve,beta_val,alpha_val,σ,eval_X,num1,eval_plus]
  rw [he]
  unfold factor reward Kernel.J Kernel.V
  simp only [target,setup,eval_mul,eval_pow,eval_div,eval_neg,eval_plus,eval_sub,num2,num99]
  have ha:=h.apos
  have hb:=h.bpos
  norm_num
  field_simp
  ring

namespace Band
variable {r t : ℝ} (h : Band r t)
include h
theorem factor_pos : 0 < factor t :=
  mul_pos (mul_pos (mul_pos (pow_pos h.apos 4) h.bpos) h.qp) h.mp

theorem reward_first : reward t false = 3*(r-21/100)/2 := by
  unfold reward
  simp only [kb,eval_div,eval_mul,eval_sub,num3,num21,h.at_r]
  have hb:=h.bpos
  norm_num
  field_simp
  ring

theorem reward_second : reward t true = 2/25 := by
  unfold reward
  simp only [kb,eval_div,eval_mul,num2]
  have hb:=h.bpos
  norm_num
  field_simp
  ring
end Band

theorem residual_control {b : Bool} {t : ℝ} (h : Band K.r t) (_hu : Use b t) :
    residual K (setup b) t + eSym K (setup b) t + eAnti K (setup b) t ≤
      factor t*(curve t*K.x-(K.z-K.u+reward t b*K.V+K.J/100)) := by
  rw [←target_eq K b h]
  linarith only [(cancelled K b t).1,charge_nn K b h]

theorem path {b : Bool} {t : ℝ} (h : Band K.r t) (hu : Use b t) :
    K.z-K.u+reward t b*K.V+K.J/100 ≤ curve t*K.x := by
  have hr:=remainder_nn K h hu
  have he:eSym K (setup b) t ≥0:=eSym_nn K b
  have ha:=eAnti_nn K b h
  have hn := (add_nonneg (add_nonneg hr he) ha).trans (residual_control K h hu)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn h.factor_pos)

def gain (r : ℝ) :=
  if r<1/4 then 3*(r-21/100)/2 else max (3*(r-21/100)/2) (2/25)

theorem reward_cases {t r : ℝ} (h : Band r t) : ∃ b, Use b t ∧ reward t b=gain r := by
  unfold gain
  by_cases hr : r<1/4
  · rw [if_pos hr]
    exact ⟨false,⟨h.lo,h.hi,by simp⟩,h.reward_first⟩
  · rw [if_neg hr]
    rcases le_total (3*(r-21/100)/2) (2/25) with hl|hl
    · rw [max_eq_right hl]
      exact ⟨true,⟨h.lo,h.hi,fun _=>h.narrow (le_of_not_gt hr)⟩,h.reward_second⟩
    rw [max_eq_left hl]
    exact ⟨false,⟨h.lo,h.hi,by simp⟩,h.reward_first⟩

theorem band_path {t : ℝ} (h : Band K.r t) :
    K.z-K.u+gain K.r*K.V+K.J/100 ≤ curve t*K.x := by
  obtain ⟨b,hu,hb⟩:=reward_cases h
  rw [←hb]
  exact path K h hu

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.target_eq
#print axioms L128.Paths.Plan.band_path
#print axioms L128.Paths.Plan.path
#print axioms L128.Paths.Plan.reward_cases
