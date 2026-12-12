import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Paths.Band

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem parameter {r : ℝ} (hl : 11/50 ≤ r) (hu : r ≤ 2/5) :
    ∃ t, Band r t := by
  let f := fun t=> Paths.A t-r*Paths.Bden t
  have hc : Continuous f := by
    have I : Continuous (fun t:ℝ=>t):= continuous_id
    exact (((I.pow 2).add (continuous_const.mul I)).add continuous_const).sub
      (continuous_const.mul (I.mul ((I.add continuous_const).pow 2)))
  have hz : (0:ℝ) ∈ Set.Icc (f 2) (f (61/100)) := by
    constructor <;> dsimp only [f,Paths.A,Paths.Bden] <;> linarith only [hl,hu]
  obtain ⟨t,⟨hti,htu⟩,he⟩:=intermediate_value_Icc' (by norm_num : (61:ℝ)/100 ≤ 2) hc.continuousOn hz
  exact ⟨t,hl,hu,hti,htu,by rw [alpha_val,beta_val];exact sub_eq_zero.mp he⟩

theorem parameter_unique {r s t : ℝ} (hs : Band r s) (ht : Band r t) : s=t := by
  have h : (t-s)*(s^2*t^2+3*s*t*(t+s)+10*s*t+s^2+t^2+6*(s+t)+9)=0 := by
    have h₁:=hs.at_r
    have h₂:=ht.at_r
    rw [alpha_val,beta_val] at h₁ h₂
    unfold Paths.A Paths.Bden at h₁ h₂
    linear_combination t*(t+3)^2*h₁ - s*(s+3)^2*h₂
  have :=hs.pos
  have :=ht.pos
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))).symm

theorem strong_path (hx : 0<K.x) :
    K.z-K.u+2/25*K.V+K.J/100 < top*K.x := by
  rcases le_total K.r (1/4) with hr|hr
  · have hlt : 69/500+2*K.r/25 < top := by unfold top;linarith only [hr]
    exact K.low.trans_lt (mul_lt_mul_of_pos_right hlt hx)
  rcases le_total K.r (2/5) with hu|hu
  · obtain ⟨t,h⟩:=parameter (by linarith only [hr]) hu
    have hm := path K h (b:=true) ⟨h.lo,h.hi,fun _=>h.narrow hr⟩
    rw [h.reward_second] at hm
    exact hm.trans_lt (mul_lt_mul_of_pos_right (curve_lt h.pos) hx)
  · exact (K.high hu).trans_lt (mul_lt_mul_of_pos_right (show 11/100 < top by
      norm_num [top]) hx)

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.parameter
#print axioms L128.Paths.Plan.parameter_unique
#print axioms L128.Paths.Plan.strong_path
