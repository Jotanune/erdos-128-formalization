import Paths.Twins

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)

open Finset
open scoped Classical

namespace Band
variable {r t s : ℝ} (h : Band r t)
include h
theorem r_as : r=Paths.A t/Paths.Bden t := by
  rw [←alpha_val,←beta_val,h.at_r,mul_div_cancel_right₀ _ h.bpos.ne']

theorem alpha_equation (hm : r*s+r*rate t*(1-r-s)=r^2) :
    t*Paths.Bden t*s=1 := by
  have hr : 0<r := by linarith only [h.lower]
  have hx : s+rate t*(1-r-s)=r := by
    apply mul_left_cancel₀ hr.ne'
    linarith only [hm]
  have ha:= h.apos
  have hb:= h.bpos
  rw [alpha_val] at ha
  rw [beta_val] at hb
  simp only [rate,σ,eval_X,num1,eval_plus,h.r_as,alpha_val] at hx
  field_simp at hx
  apply mul_left_cancel₀ (show t+2≠0 by linarith only [h.pos])
  apply mul_left_cancel₀ hb.ne'
  unfold Paths.A Paths.Bden at *
  linarith only [hx]

theorem codeg : r*rate t*(t*Paths.Bden t)=t*(t+1) := by
  have ha:= h.apos
  have hb:= h.bpos
  rw [alpha_val] at ha
  rw [beta_val] at hb
  simp only [rate,σ,eval_X,num1,eval_plus,h.r_as,alpha_val]
  field_simp
  ring
end Band

namespace Extremal
variable {K} {t : ℝ} (h : Extremal K t)
include h

theorem size_exact {c : Classes K} (hc : Canonical K c) :
    ∀ i∈c.U,c.size i=1/(t*Paths.Bden t) := by
  intro i hi
  have hz:=h.band.alpha_equation (h.mass_equation hc hi)
  have ht:=h.band.pos
  have hb:=h.band.bpos
  rw [beta_val] at hb
  rw [eq_div_iff (mul_pos ht hb).ne',mul_comm,hz]

theorem count_exact {c : Classes K} (hc : Canonical K c) : (c.U.card:ℝ)=t*Paths.Bden t := by
  have hm :=c.masses (h.size_exact hc)
  have hb:=h.band.bpos
  rw [beta_val] at hb
  rw [←mul_div_assoc,mul_one,div_eq_iff (mul_pos h.band.pos hb).ne',one_mul] at hm
  exact hm

theorem degrees_exact {c : Classes K} (hc : Canonical K c)
    {i : ι} (hi : i∈c.U) : ((c.adjacent i).card:ℝ)=t*Paths.A t := by
  have hd:=c.degree (h.size_exact hc) hi
  rw [h.reg i (c.pos _ hi),←mul_div_assoc,mul_one] at hd
  have hb:=h.band.bpos
  rw [beta_val] at hb
  rw [eq_div_iff (mul_pos h.band.pos hb).ne',h.band.r_as] at hd
  rw [←hd]
  field_simp
  ring

theorem common_exact {c : Classes K} (hc : Canonical K c)
    {i j : ι} (hi : i∈c.U) (hj : j∈c.U) (he : i≠j) (hz : K.W i j=0) :
    ((c.common i j).card:ℝ)=t*(t+1) := by
  have hp := c.common_count (h.size_exact hc) hi hj
  have hb:=h.band.bpos
  rw [beta_val] at hb
  rw [h.nonedge hc hi (c.pos j hj) (by rw [c.fixed _ hj];exact Ne.symm he) hz,
    ←mul_div_assoc,mul_one,eq_div_iff (mul_pos h.band.pos hb).ne',h.band.codeg] at hp
  exact hp.symm

theorem find_nonedge {c : Classes K} (hc : Canonical K c) {i : ι} (hi : i∈c.U) :
    ∃ j∈c.U,i≠j ∧ K.W i j=0 := by
  by_contra! hz
  have he : c.adjacent i=c.U.erase i := by
    ext j
    rw [Classes.adjacent,mem_filter,mem_erase]
    constructor
    · rintro ⟨hj,hw⟩
      exact ⟨by rintro rfl;rw [Classes.no_loop] at hw;norm_num at hw,hj⟩
    · rintro ⟨hne,hj⟩
      exact ⟨hj,(c.two i hi j hj).resolve_left (hz j hj (Ne.symm hne))⟩
  have hn :=c.nonempty
  have hl : 1≤ c.U.card:=card_pos.mpr hn
  have hcard : ((c.adjacent i).card:ℝ)=(c.U.card:ℝ)-1 := by
    rw [he,card_erase_of_mem hi,Nat.cast_sub hl,Nat.cast_one]
  rw [h.degrees_exact hc hi,h.count_exact hc] at hcard
  have hdeg := h.degrees_exact hc hi
  have hA:=h.band.apos
  rw [alpha_val] at hA
  have hpos : 0 < (c.adjacent i).card := by
    exact_mod_cast (show (0:ℝ)<(c.adjacent i).card by rw [hdeg];exact mul_pos h.band.pos hA)
  have hk : (1:ℝ)≤t*Paths.A t := by rw [←hdeg];exact_mod_cast (show 1 ≤ (c.adjacent i).card from hpos)
  have hu := mul_le_mul_of_nonneg_right h.band.upper (mul_pos h.band.pos h.band.bpos).le
  rw [←mul_assoc,mul_right_comm,←h.band.at_r,alpha_val,beta_val] at hu
  linarith only [hu,hk,hcard]
end Extremal

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.Band.alpha_equation
#print axioms L128.Paths.Plan.Extremal.size_exact
#print axioms L128.Paths.Plan.Extremal.count_exact
#print axioms L128.Paths.Plan.Extremal.degrees_exact
#print axioms L128.Paths.Plan.Extremal.common_exact
#print axioms L128.Paths.Plan.Extremal.find_nonedge
