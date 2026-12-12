import PetersenStability.Links

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


namespace Plan

variable (p : Plan G w)


def tinted (S : Set V) (a : Name) := restricted (p.team a) S
def tone (S : Set V) (a : Name) := load (p.tinted S a)/load (p.team a)

theorem tone_exact (S : Set V) (a : Name) :
    load (p.tinted S a)=load (p.team a)*p.tone S a := by
  rw [tone,mul_div_cancel₀ _ (p.mass_ok a).ne']

theorem tone_full (S : Set V) : Inside (p.tone S) := by
  intro a
  exact ⟨div_nonneg (load_nn (set_nn (p.team_nn a) S)) (p.mass_ok a).le,
    (div_le_one (p.mass_ok a)).mpr (load_le (set_le (p.team_nn a) S))⟩

theorem tone_opposite (S : Set V) (a : Name) :
    load (p.tinted Sᶜ a)=load (p.team a)*(1-p.tone S a) := by
  have E : load (p.tinted S a)+load (p.tinted Sᶜ a)=load (p.team a) := by
    rw [←load_add]
    exact congrArg load (split_at (p.team a) S)
  linarith only [E,p.tone_exact S a]

theorem tint_cost (S : Set V) (a b : Name) :
    (199979/2000000)^2*mono (p.tone S a) (p.tone S b) ≤
      interaction G (p.tinted S a) (p.tinted S b)+
      interaction G (p.tinted Sᶜ a) (p.tinted Sᶜ b)+vacancy G (p.team a) (p.team b) := by
  have K : vacancy G (p.tinted S a) (p.tinted S b)+vacancy G (p.tinted Sᶜ a) (p.tinted Sᶜ b)
      ≤vacancy G (p.team a) (p.team b) := vacancy_same G (p.team_nn a) (p.team_nn b) S
  apply le_trans (b:=load (p.team a)*load (p.team b)*mono (p.tone S a) (p.tone S b))
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (p.mass_min a) (p.mass_min b)
      (by norm_num) (p.mass_ok a).le) (mono_nn (p.tone_full S a) (p.tone_full S b))
  unfold vacancy at K ⊢
  rw [p.tone_exact S a,p.tone_exact S b,p.tone_opposite S a,p.tone_opposite S b] at K
  unfold mono
  linarith only [K]

theorem tint_total (S : Set V) :
    edgeSum (fun a b=>interaction G (p.tinted S a) (p.tinted S b))≤
      2*energy G (restricted w S) := by
  apply links_cap G _ (fun a=>set_nn (p.team_nn a) S)
  intro v
  by_cases h : v∈S
  · simpa only [cover,tinted,restricted,if_pos h] using p.against v
  simp [cover,tinted,restricted,h]

theorem almost_pure (S : Set V) (h : cutInternalEnergy G w S≤3/100) :
    mixed (p.tone S)<6+1/250 := by
  have H := edge_le (fun a b _=>p.tint_cost S a b)
  rw [edge_scale,edge_add,edge_add] at H
  have E : edgeSum (fun a b=>vacancy G (p.team a) (p.team b))=2*p.holes := by
    rw [holes,edge_sum,mul_div_cancel₀ _ (show (2:ℝ)≠0 by norm_num)]
    rfl
  rw [E] at H
  change (199979/2000000)^2*mixed (p.tone S)≤_ at H
  unfold cutInternalEnergy at h
  linarith only [H,p.tint_total S,p.tint_total Sᶜ,p.hole_bound,h]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.tint_cost
#print axioms L128.PetersenStability.Plan.almost_pure

