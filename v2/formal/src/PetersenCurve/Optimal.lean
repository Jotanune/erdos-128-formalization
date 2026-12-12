import PetersenCurve.Examples

/- The supremum ranges over all finite simple graphs in Type.  No
unbounded order or regularity restriction is imposed. The pointwise
upper bound above holds at any universe level. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {r I ε : ℝ}

def costs (I : ℝ) : Set ℝ :=
  {u | ∃ (V : Type) (hV : Fintype V) (G : SimpleGraph V) (w : V → ℝ),
    TriangleFree G ∧ @Normalized V hV w ∧ @cut V hV G w ≤ I ∧ @beta V hV G w = u}

theorem with_budget (h : Realised r) (hc : budget r ≤ I) : height r ∈ costs I := by
  obtain ⟨V,hV,G,w,tf,hw,hb,hh,-⟩ := h
  exact ⟨V,hV,G,w,tf,hw,hb.le.trans hc,hh⟩

theorem upper_costs (hu : I≤3/100) : ∀ b∈costs I,b ≤ profile I := by
  rintro _ ⟨V,hV,G,w,tf,hw,hc,rfl⟩
  letI := hV
  exact upper tf hw hc hu

theorem approach (hl : 0≤I) (hu : I≤3/100) (he : 0<ε) :
    ∃ b∈costs I, profile I-ε < b := by
  obtain ⟨hr,hs,hb,ht⟩ := point_data hl hu
  rcases hs.eq_or_lt with h|h
  · rw [h] at hb ht
    exact ⟨_,with_budget Examples.edge hb.le,by linarith only [ht,he]⟩
  have H := lt_min h (show point I < point I+ε by linarith)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn H
  obtain ⟨k,l⟩ := lt_min_iff.mp hq'
  have u := Examples.rational q (hr.trans hq.le) k.le
  refine ⟨_,with_budget u ((budget_decreasing hq k.le).le.trans hb.le),?_⟩
  linarith only [height_change hq.le k.le,ht,l]

theorem profile_isLUB (hl : 0≤I) (hu : I≤3/100) : IsLUB (costs I) (profile I) := by
  refine ⟨fun _ h=>upper_costs hu _ h,?_⟩
  intro u h
  apply le_of_not_gt
  intro hs
  obtain ⟨b,hb,he⟩ := approach hl hu (sub_pos.mpr hs)
  linarith only [he,show b≤u from h hb]

/-- Exact bipartisation profile, finite weighted case. -/
theorem finite_profile (hl : 0≤I) (hu : I≤3/100) :
    sSup (costs I) = (Real.sqrt (1+32*I)-1)/8-I := by
  obtain ⟨b,hb,-⟩ := approach hl hu (show (0:ℝ)<1 by norm_num)
  exact (profile_isLUB hl hu).csSup_eq ⟨b,hb⟩

end
end L128.PetersenCurve
#check L128.PetersenCurve.finite_profile
#print axioms L128.PetersenCurve.approach
#print axioms L128.PetersenCurve.finite_profile

