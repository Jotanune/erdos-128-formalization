import Paths.Strong
import Paths.Converse

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)

open Finset
open scoped Classical
/-- The nonnegative branch of the equation r=A/B on the relevant arc. -/
def Arc (r t : ℝ) : Prop :=
  0 < t ∧ 1 ≤ t^2+t ∧ t≤2 ∧ r=(t^2+3*t+1)/(t*(t+3)^2)

theorem arc_iff {r t : ℝ} (hl : 11/50 ≤ r) (hu : r ≤ 2/5) :
    Arc r t ↔ Band r t := by
  constructor
  · rintro ⟨hp,hm,ht,he⟩
    have H : 61/100 ≤ t := by
      by_contra! h
      linarith only [hm,h,mul_lt_mul_of_pos_left h hp]
    refine ⟨hl,hu,H,ht,?_⟩
    rw [alpha_val,beta_val]
    exact ((eq_div_iff (by positivity : t*(t+3)^2≠0)).mp he).symm
  intro h
  have he:=h.at_r
  have hp:=h.bpos
  rw [alpha_val,beta_val] at he
  rw [beta_val] at hp
  refine ⟨h.pos,?_,h.hi,(eq_div_iff hp.ne').mpr he.symm⟩
  by_contra! hlt
  have hfail:=mul_lt_mul_of_pos_left hlt (show 0<2*t+5 by linarith only [h.pos])
  have hq := mul_le_mul_of_nonneg_right hu hp.le
  unfold Paths.A Paths.Bden at he
  unfold Paths.Bden at hq
  linarith only [he,hq,hfail]

/-- Path estimate on any finite real probability space, including collisions. -/
theorem finite_path (hx : 0 < K.path₃) :
    K.path₄+2/25*K.V+K.J/100 < (15811580413566/10^14)*K.path₃ := by
  rw [K.path₃_eq] at hx
  rw [K.path₃_eq,K.path₄_eq]
  exact strong_path K hx

/-- Both density-sensitive bounds with the same equality classes up to null sites. -/
theorem finite_band (hl : 11/50 ≤ K.r) (hu : K.r ≤ 2/5) :
    ∃ t, Arc K.r t ∧ (∀ s, Arc K.r s → s=t) ∧
      K.path₄+gain K.r*K.V+K.J/100 ≤ curve t*K.path₃ ∧
      (K.r-curve t)*K.path₃ + (4/5)*gain K.r*K.V ≤ K.u ∧
      (K.r-curve t)*K.r^2 ≤ (K.r-curve t)*K.path₃ + (4/5)*gain K.r*K.V ∧
      (K.path₄+gain K.r*K.V+K.J/100=curve t*K.path₃ ↔ Examples K) ∧
      (K.u=(K.r-curve t)*K.r^2 ↔ Examples K) := by
  obtain ⟨t,h,huq,hb,hc,_⟩:=band_bounds K hl hu
  rw [K.path₃_eq,K.path₄_eq]
  refine ⟨t,(arc_iff hl hu).mpr h,fun s hs=>huq s ((arc_iff hl hu).mp hs),hb,hc,?_,equality K h⟩
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (sub_nonneg.mp K.V_nn) h.curve_lower.le)
    (mul_nonneg (mul_pos (by norm_num : (0:ℝ)<4/5) h.gain_pos).le K.V_nn)

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.finite_path
#print axioms L128.Paths.Plan.finite_band
#check L128.Paths.Plan.finite_path
#check L128.Paths.Plan.finite_band
