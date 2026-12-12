import Paths.Centre

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem scale_tri (a t u : ℝ) :
    tri K (t*a) a (a*u)=a^2*K.tri_cost t u := by
  unfold tri Kernel.tri_cost
  ring

theorem scale_rebate (a t u s : ℝ) :
    rebate K a (a*s) ((t-3+3*u)*a) (2*(t-3/2)*a) (2*(1/2-u)*a)=a^3*K.bill t u s := by
  unfold rebate Kernel.bill Kernel.U Kernel.U' Kernel.delta
  ring

def tilt (x : ℝ) := val x g/val x α
def rate (x : ℝ) := val x σ/val x α
def boost (x : ℝ) := val x π/val x α^2

namespace Band
variable {r t : ℝ} (h : Band r t)
include h
theorem delta : val t π = val t α*(1-rate t) := by
  unfold rate
  rw [mul_sub,mul_one,mul_div_cancel₀ _ h.apos.ne',pi_val,alpha_val]
  simp only [σ,eval_plus,eval_X,num1]

theorem admissible : 2 ≤ val t v ∧ tilt t ≤ 1/2 ∧ rate t ≤ 1/2 ∧ 0 ≤ boost t := by
  have hh := h.hpos
  rw [spec_h,←alpha_val] at hh
  refine ⟨?_,(div_le_iff₀ h.apos).mpr ?_,(div_le_iff₀ h.apos).mpr ?_,div_nonneg h.ppos.le
         (sq_nonneg _)⟩
  · simp only [v,eval_plus,eval_X,num2]
    linarith only [h.pos]
  · linarith only [hh]
  · rw [alpha_val]
    simp only [Paths.A,σ,eval_plus,eval_X,num1]
    linarith only [h.floor]

theorem adjustment : 2*boost t/(1-rate t)^2=2/val t π := by
  have hd : 0<1-rate t := by linarith only [h.admissible.2.2.1]
  unfold boost
  apply (div_eq_div_iff (sq_pos_of_pos hd).ne' h.ppos.ne').mpr
  rw [h.delta]
  have ha:=h.apos
  field_simp
  ring
end Band

theorem charge_eq {t : ℝ} (b : Bool) (h : Band K.r t) :
    charge K (setup b) t = val t π*val t α^4*val t q*val t β^2*
      K.S (val t v) (tilt t) (rate t) (boost t) := by
  have hg : val t g=val t α*tilt t := (mul_div_cancel₀ _ h.apos.ne').symm
  have hs : val t σ=val t α*rate t := (mul_div_cancel₀ _ h.apos.ne').symm
  have hc : val t C=(val t v-3+3*tilt t)*val t α := by
    rw [add_mul,mul_assoc, mul_comm (tilt t) (val t α),←hg]
    norm_num [v,α,C,g,π]
    ring
  have hn : val t N = val t v-3/2 := by norm_num [v,N];ring
  have hh : 2*val t H=2*(1/2-tilt t)*val t α := by
    rw [spec_h,←alpha_val,hg]
    ring
  simp only [charge,setup,eval_mul,eval_pow,num2]
  rw [hg,hs,hc,hn,hh,scale_tri,scale_rebate]
  unfold Kernel.S
  rw [h.adjustment]
  unfold boost
  have hp := h.ppos
  have ha := h.apos
  field_simp
  ring

theorem charge_nn {t : ℝ} (b : Bool) (h : Band K.r t) :
    0 ≤ charge K (setup b) t := by
  rw [charge_eq K b h]
  obtain ⟨hv,hg,hs,hk⟩ := h.admissible
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h.ppos.le (pow_nonneg h.apos.le _))
    h.qp.le) (sq_nonneg _)) (K.S_nonneg hv hg hs hk)

theorem eSym_nn {t : ℝ} (b : Bool) : 0 ≤ eSym K (setup b) t := by
  unfold eSym
  apply mul_nonneg _ (K.phi_nonneg _ _ _ _)
  simp only [setup,eval_pow]
  exact sq_nonneg _

theorem eAnti_nn {t : ℝ} (b : Bool) (h : Band K.r t) : 0 ≤ eAnti K (setup b) t := by
  unfold eAnti
  apply mul_nonneg _ (K.psi_nonneg _)
  simp only [setup,eval_pow,eval_div,eval_mul,eval_sub,num12]
  have he:=h.qpos
  have hp:=h.qp
  positivity

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.charge_eq
#print axioms L128.Paths.Plan.charge_nn
#print axioms L128.Paths.Plan.eSym_nn
#print axioms L128.Paths.Plan.eAnti_nn
