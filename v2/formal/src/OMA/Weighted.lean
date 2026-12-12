import OMA.Peel

/-! No optimization over graphs. The contrapositive produces a half
directly and works on any subweight of an obstructed graph. -/
namespace L128.OMA.Potential
open Erdos128 Universal
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H w : V → ℝ}
variable {t b c : ℝ} {φ : ℝ → ℝ}

theorem extend {z : V → ℝ} (hf : PhysicalHalf H z) (hh : Subweight w H) :
    PhysicalHalf w z :=
  ⟨fun v => ⟨(hf.1 v).1, (hf.1 v).2.trans (hh v).2⟩,hf.2⟩

theorem Profile.half (hf : Profile φ b) (tf : TriangleFree G)
    {H : V → ℝ} (hn : ∀ v, 0 ≤ H v) {t : ℝ} (hm : ∑ v, H v = 1/2+t)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (he : energy G H ≤ φ t) :
    ∃ z, PhysicalHalf H z ∧ Preserves (energy G H) (φ t) (energy G z) b := by
  rcases ht.eq_or_lt with hz | hp
  · subst t
    rw [add_zero] at hm
    rw [hf.start] at he ⊢
    exact ⟨H,⟨fun v => ⟨hn v,le_rfl⟩,hm⟩,he,fun h => h⟩
  have hm' : 0 < 1/2+t := by linarith
  rcases le_or_gt (energy G H) 0 with hz | he'
  · let a := (1/2)/(1/2+t)
    have ha : 0 ≤ a := div_nonneg (by norm_num) hm'.le
    have hu : a ≤ 1 := (div_le_one hm').mpr (by linarith)
    have h₀ : energy G (fun v => a*H v) < b := by
      rw [energy_scale]
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz) hf.pos
    refine ⟨fun v => a*H v,⟨fun v => ⟨mul_nonneg ha (hn v),
      mul_le_of_le_one_left (hn v) hu⟩,?_⟩,h₀.le,fun _ => h₀⟩
    rw [← Finset.mul_sum,hm]
    exact div_mul_cancel₀ _ hm'.ne'
  obtain ⟨p,hp',step⟩ := hf.step t hp ht'
  obtain ⟨v,hv,hh⟩ := root G hn hm hm' hp' he'
  obtain ⟨small,large⟩ := step _ _ _ hv he hh
  rcases le_total (weightedDegree G H v) t with hd|hd
  · obtain ⟨hs,hm₁,he₁⟩ := remove_all tf hn hm v
    have h := small hd
    rw [← he₁] at h
    obtain ⟨z,hz,hb,hb'⟩ := hf.half tf (fun u => (hs u).1) hm₁
      (sub_nonneg.mpr hd) (by linarith only [hv,ht']) h.1
    exact ⟨z,extend hz hs,hb,fun hlt => hb' (h.2 hlt)⟩
  · obtain ⟨z,hz,hez⟩ := remove_part tf hn hm hp v hd
    exact ⟨z,hz,by rw [hez]; exact large hd⟩
termination_by (support H).card
decreasing_by exact remove_support G H v hv

theorem Profile.lower (hf : Profile φ b) (tf : TriangleFree G)
    (hc : NoCheapHalf G w b) (hs : Subweight w H) (hm : ∑ v, H v = 1/2+t)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) : φ t ≤ energy G H := by
  by_contra! h
  obtain ⟨z,hz,hb⟩ := hf.half tf (fun u => (hs u).1) hm ht ht' h.le
  exact (hb.2 h).not_ge (hc z (extend hz hs))

theorem Profile.strict (hf : Profile φ b) (tf : TriangleFree G)
    (hc : ∀ f, PhysicalHalf w f → b < energy G f) (hs : Subweight w H)
    (hm : ∑ v, H v = 1/2+t) (ht : 0 ≤ t) (ht' : t ≤ 1/2) : φ t < energy G H := by
  by_contra! h
  obtain ⟨z,hz,hb⟩ := hf.half tf (fun u => (hs u).1) hm ht ht' h
  exact (hc z (extend hz hs)).not_ge hb.1

theorem subweight_floor (tf : TriangleFree G) (hc : StrictCE G w)
    (hs : Subweight w H) (hm : ∑ v, H v = 1/2+t) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    1/50 + 2/25*t + t^2/8 < energy G H := by
  have h := original.profile.strict tf hc hs hm ht ht'
  unfold F at h
  linarith only [h]

theorem density_floor (tf : TriangleFree G) (hw : Normalized w) (hc : StrictCE G w) :
    73/400 < 2*energy G w := by
  have h := subweight_floor (w:=w) (H:=w) (t:=1/2) tf hc
    (fun v => ⟨hw.1 v,le_rfl⟩) (by rw [hw.2]; norm_num) (by norm_num) le_rfl
  linarith only [h]

theorem sparse_halves (tf : TriangleFree G) (hw : Normalized w)
    (hl : 2*energy G w ≤ 73/400) : HasHalfAtMost G w (1/50) := by
  obtain ⟨z,hz,hb⟩ := original.profile.half tf hw.1 (t:=1/2) (by rw [hw.2]; norm_num)
    (by norm_num) le_rfl (by unfold F; linarith only [hl])
  exact ⟨z,hz,hb.1⟩

/-- Heavy branch of S160 and IN23, including the two endpoints. -/
theorem heavy (tf : TriangleFree G) (hc : NoCheapHalf G w b)
    (hl : 23/1000 ≤ b) (hu : b < 1/16) (hs : Subweight w H)
    (hm : ∑ v, H v = (1+t)/2) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2*b+4*b*t+2/25*t^2 ≤ 2*energy G H := by
  have h := (universal hl hu).profile.lower tf hc hs (t:=t/2)
    (by linarith only [hm]) (by linarith) (by linarith)
  unfold F at h
  linarith only [h]

end
end L128.OMA.Potential
#print axioms L128.OMA.Potential.Profile.half
#print axioms L128.OMA.Potential.density_floor
#print axioms L128.OMA.Potential.sparse_halves
#print axioms L128.OMA.Potential.heavy
