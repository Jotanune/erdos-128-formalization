import PetersenCurve.Force

/- Eliminate the parameter and take the tangent at the Petersen budget. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23
noncomputable section
set_option maxHeartbeats 1300000
variable {r s I : ℝ}

theorem point_data (hl : 0 ≤ I) (hu : I ≤ 3/100) :
    2/5 ≤ point I ∧ point I ≤ 1/2 ∧ budget (point I)=I ∧
    height (point I)=profile I := by
  have hn := Real.sqrt_nonneg (1+32*I)
  have he := Real.sq_sqrt (show 0 ≤ 1+32*I by linarith)
  unfold point budget height profile
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    nlinarith only [h,hu,he]
  · by_contra! h
    nlinarith only [h,hl,he,hn]
  · linarith only [he]
  · linarith only [he]

theorem budget_decreasing (hrs : r<s) (hs : s≤1/2) : budget s < budget r := by
  unfold budget
  linarith only [mul_pos (sub_pos.mpr hrs) (show 0<3/2-r-s by linarith)]

theorem height_decreasing (hr : 3/8≤r) (hrs : r<s) : height s < height r := by
  unfold height
  linarith only [mul_pos (sub_pos.mpr hrs) (show 0<r+s-1/2 by linarith)]

theorem height_change (hrs : r ≤ s) (hs : s≤1/2) :
    height r - height s ≤ s-r := by
  unfold height
  linarith only [mul_nonneg (sub_nonneg.mpr hrs) (show 0≤5/2-r-s by linarith)]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem upper (tf : TriangleFree G) (hw : Normalized w)
    (hc : cut G w ≤ I) (hu : I ≤ 3/100) : beta G w ≤ profile I := by
  obtain ⟨hr,hs,hb,ht⟩ := point_data ((cut_nn G hw).trans hc) hu
  rw [←ht]
  exact extension_upper tf hw (start_data.2.1.le.trans hr) hs (hc.trans hb.symm.le)

theorem half (tf : TriangleFree G) (hw : Normalized w)
    (hc : cut G w ≤ I) (hu : I ≤ 3/100) : HasHalfAtMost G w (profile I) := by
  obtain ⟨f,hf,he,-⟩ := minimum G hw
  exact ⟨f,hf,he.le.trans (upper tf hw hc hu)⟩

theorem envelope (tf : TriangleFree G) (hw : Normalized w)
    (hc : cut G w ≤ 3/100) :
    4*(cut G w+beta G w)^2 ≤ cut G w-beta G w ∧
    4*beta G w-cut G w ≤ 1/20-5/7*(3/100-cut G w) := by
  have h := upper tf hw le_rfl hc
  obtain ⟨hr,hs,hb,ht⟩ := point_data (cut_nn G hw) hc
  rw [←ht] at h
  have hh : 0≤beta G w := by
    obtain ⟨f,hf,he,-⟩ := minimum G hw
    exact (energy_nonneg _ (fun v => (hf.1 v).1)).trans he.le
  let r := point (cut G w)
  have a : 4*(budget r+height r)^2=budget r-height r := by unfold budget height;ring
  have b : 4*height r-budget r+20/7*(r-2/5)^2=1/20-5/7*(3/100-budget r) := by
    unfold budget height
    ring
  change budget r=_ at hb
  rw [hb] at a b
  change beta G w≤height r at h
  refine ⟨?_,?_⟩
  · have hq := pow_le_pow_left₀ (add_nonneg (cut_nn G hw) hh)
      (add_le_add (le_refl (cut G w)) h) 2
    linarith only [a,hq,h]
  · linarith only [b,h,sq_nonneg (r-2/5)]

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.upper
#print axioms L128.PetersenCurve.half
#print axioms L128.PetersenCurve.envelope

