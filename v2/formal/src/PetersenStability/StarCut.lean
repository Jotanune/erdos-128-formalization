import PetersenStability.Lock

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem star_complement {f : Colour} (h : Star f) : Star (fun a=> !f a) := by
  obtain ⟨s,b,h⟩:=h
  refine ⟨s,!b,?_⟩
  intro a
  dsimp only
  rw [h]
  unfold painted
  split_ifs <;> rfl

theorem complement_cost (G : SimpleGraph V) (w : V → ℝ) (S : Set V) :
    cutInternalEnergy G w Sᶜ=cutInternalEnergy G w S := by
  rw [cutInternalEnergy,cutInternalEnergy,compl_compl,add_comm]

namespace Plan

variable (p : Plan G w)


def Follows (S : Set V) (s : Fin 5) : Prop :=
  ∀a v, v∈p.field a → 0<w v → sided S v=spoke s a

theorem strict_colour {S : Set V} (hc : IsMinimumInternalCut G w S)
    (h : cutInternalEnergy G w S ≤3/100) (a : Name) (u : V) (hu : u∈p.field a)
    (hw : 0<w u) : sided S u=majority (p.tone S) a := by
  have E := p.aligned S h
  have H := majority_star (p.tone_full S) (p.almost_pure S h)
  cases q : majority (p.tone S) a
  · have hh:=p.blocked E.1 hc H hu q hw
    simp [sided,hh]
  have hh:=p.blocked E.2 (minimum_comp hc) (star_complement H) hu (by simp [q]) hw
  have K : u∈S := by simpa using hh
  simp [sided,K]

include p in
theorem stellar (h : cut G w≤3/100) :
    ∃ (s : Fin 5) (S : Set V), p.Follows S s ∧ cutInternalEnergy G w S=cut G w := by
  obtain ⟨S,hs,-⟩:=ordered G w
  have hc : IsMinimumInternalCut G w S:=fun T=>hs.trans_le (cut_le G w T)
  have hh : cutInternalEnergy G w S ≤3/100:=hs.trans_le h
  have K:=p.strict_colour hc hh
  obtain ⟨s,b,H⟩:=majority_star (p.tone_full S) (p.almost_pure S hh)
  cases b
  · refine ⟨s,Sᶜ,?_,(complement_cost G w S).trans hs⟩
    intro a v hv hw
    rw [side_comp,K a v hv hw,H,painted]
    cases spoke s a <;> rfl
  refine ⟨s,S,?_,hs⟩
  intro a v hv hw
  rw [K a v hv hw,H,painted]
  cases spoke s a <;> rfl

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.strict_colour
#print axioms L128.PetersenStability.Plan.stellar

