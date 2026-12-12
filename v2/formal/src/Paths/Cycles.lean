import Paths.Spectral

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


namespace Band
variable {r t : ℝ} (h : Band r t)
include h
theorem rate_gt : r<rate t := by
  have hh := Wide.regular h.lo h.hi
  simp only [eval_sub,eval_mul,eval_pow] at hh
  apply (lt_div_iff₀ h.apos).mpr
  apply lt_of_mul_lt_mul_right _ h.bpos.le
  rw [mul_right_comm,←h.at_r]
  linarith only [hh]

theorem curve_relation : curve t=(1-2*r)*rate t := by
  have hr : r=Paths.A t/Paths.Bden t := by
    have hh := h.at_r
    rw [alpha_val,beta_val] at hh
    exact (eq_div_iff (beta_val t ▸ h.bpos : 0<Paths.Bden t).ne').mpr hh.symm
  have ha:= h.apos
  have hb:= h.bpos
  rw [alpha_val] at ha
  rw [beta_val] at hb
  simp only [hr,rate,curve,σ,alpha_val,eval_X,num1,eval_plus]
  field_simp
  left
  ring

theorem curve_upper : r-curve t < 2*r^2 := by
  rw [h.curve_relation]
  have hs : 0<1-2*r := by linarith only [h.upper]
  linarith only [mul_lt_mul_of_pos_left h.rate_gt hs]

theorem curve_lower : 0 < r-curve t := by
  have hb:= h.bpos
  have ha:= h.apos
  rw [alpha_val] at ha
  rw [beta_val] at hb
  have he : r*Paths.Bden t=Paths.A t := by rw [←alpha_val,←beta_val,←h.at_r]
  unfold curve
  rw [sub_pos,div_lt_iff₀ (mul_pos ha hb),mul_comm r, mul_assoc, mul_comm (Paths.Bden t) r,he]
  have ht:=h.pos
  have hh : 0 < t^3+4*t^2+5*t+3 := by positivity
  unfold Paths.A Paths.Bden
  linarith only [hh]

theorem gain_pos : 0<gain r := by
  have hs : 0 < 3*(r-21/100)/2 := by linarith only [h.lower]
  unfold gain
  split
  · exact hs
  · exact hs.trans_le (le_max_left _ _)

theorem cubic : (4-6*r^2)*gain r ≤ 20*r^3 := by
  have hl := spectral_polynomial h.lower h.upper
  unfold gain
  by_cases hu : r<1/4
  · rw [if_pos hu]
    exact hl
  have hu' := le_of_not_gt hu
  rw [if_neg hu]
  rcases le_total (2/25) (3*(r-21/100)/2) with hf|hf
  · rw [max_eq_left hf]
    exact hl
  rw [max_eq_right hf]
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hu' 2
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hu' 3
  linarith only [h₂,h₃]
end Band

theorem cycle_bound {t : ℝ} (h : Band K.r t) :
    (K.r-curve t)*K.x + (4/5)*gain K.r*K.V ≤ K.u := by
  obtain ⟨ξ,hu,hz⟩:=K.spectral
  have hp := band_path K h
  have hq : K.z-K.u+gain K.r*K.V ≤ curve t*K.x := by linarith only [hp,K.J_nn]
  exact spectral_step K.r_nn (sub_nonneg.mp K.V_nn) h.curve_upper.le h.gain_pos.le
    h.cubic hu hz hq

theorem absolute {t : ℝ} (h : Band K.r t) :
    (K.r-curve t)*K.r^2 ≤ K.u ∧
    (K.u=(K.r-curve t)*K.r^2 → K.V=0) := by
  have hp:= cycle_bound K h
  have hg := mul_nonneg (mul_pos (by norm_num : (0:ℝ)<4/5) h.gain_pos).le K.V_nn
  have hh := mul_le_mul_of_nonneg_left (sub_nonneg.mp K.V_nn) h.curve_lower.le
  constructor
  · linarith only [hp,hg,hh]
  · intro he
    rcases K.V_nn.eq_or_lt with hl|hl
    · exact hl.symm
    · linarith only [hp,hh,he,mul_pos (mul_pos (by norm_num : (0:ℝ)<4/5) h.gain_pos) hl]

theorem band_bounds (hl : 11/50 ≤ K.r) (hu : K.r ≤ 2/5) :
    ∃ t, Band K.r t ∧ (∀ s,Band K.r s → s=t) ∧
      K.z-K.u+gain K.r*K.V+K.J/100 ≤ curve t*K.x ∧
      (K.r-curve t)*K.x + (4/5)*gain K.r*K.V ≤ K.u ∧
      (K.r-curve t)*K.r^2 ≤ K.u := by
  obtain ⟨t,h⟩:=parameter hl hu
  exact ⟨t,h,fun _ hs=>parameter_unique hs h,band_path K h,cycle_bound K h,(absolute K h).1⟩

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.cycle_bound
#print axioms L128.Paths.Plan.absolute
#print axioms L128.Paths.Plan.band_bounds
