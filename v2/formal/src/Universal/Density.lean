import Erdos128.OriginalDomain
import Verify.Cover

/-! Common weighted density domain and node mixing for S130 and S136. -/
namespace L128.Universal
open Erdos128 Cover
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {b : ℝ}

def density (G : SimpleGraph V) (w : V → ℝ) : ℝ := 2 * energy G w

theorem domain (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w b) :
    8 * b ≤ density G w ∧ density G w ≤ 1/2 := by
  have hp := ce _ (proportionalHalf_feasible hw)
  rw [energy_proportionalHalf] at hp
  unfold density
  constructor
  · linarith only [hp]
  · linarith only [weighted_mantel_normalized G tf hw]

def bands (k : ℚ) : List Band :=
  [⟨"west",8*k,59/200⟩,⟨"centre",59/200,3197/10000⟩,⟨"east",3197/10000,1/2⟩]

theorem reduce {k : ℚ} (tf : TriangleFree G) (hw : Normalized w)
    (hc : Cover.check (8*k) (1/2) (bands k) = true)
    (hex : ∀ s ∈ bands k, Holds s (density G w) → NoCheapHalf G w k → False) :
    HasCheapHalf G w k := by
  by_contra hn
  have ce := (noCheapHalf_iff_not_hasCheapHalf G w k).mpr hn
  obtain ⟨hl,hh⟩ := domain tf hw ce
  obtain ⟨s,hs,hm⟩ := Cover.sound hc (x := density G w) (by push_cast; exact hl)
    (by push_cast; exact hh)
  exact hex s hs hm ce

theorem cover130 : Cover.check (117/625) (1/2) (bands (117/5000)) = true := by decide +kernel
theorem cover136 : Cover.check (233/1250) (1/2) (bands (233/10000)) = true := by decide +kernel

theorem cover138 : Cover.check (93/500) (1/2) (bands (93/4000)) = true := by decide +kernel

/-- All node expressions have the same residual multiplier M. -/
theorem linear_nodes {l h r M A B : ℝ} (hl : l ≤ r) (hh : r ≤ h) (hne : l < h)
    (ha : (l-r)*M ≤ A) (hb : (h-r)*M ≤ B) :
    0 ≤ (1-(r-l)/(h-l))*A + (r-l)/(h-l)*B := by
  have hd := sub_pos.mpr hne
  have ht := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hu := (div_le_one hd).mpr (show r-l ≤ h-l by linarith)
  have he : (1-(r-l)/(h-l))*((l-r)*M) + (r-l)/(h-l)*((h-r)*M) = 0 := by
    field_simp
    ring
  exact he.symm.le.trans (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hb ht))

/-- The extra interior node u may vary between policies. -/
theorem quadratic_nodes {l h r M A B C u : ℝ} (hl : l ≤ r) (hh : r ≤ h) (hne : l < h)
    (hu : 0 ≤ u) (hv : u ≤ 1)
    (ha : (l-r)*M ≤ A) (hb : ((l+u*(h-l))-r)*M ≤ B) (hc : (h-r)*M ≤ C) :
    let t := (r-l)/(h-l)
    0 ≤ u*(1-t)^2*A + t*(1-t)*B + (1-u)*t^2*C := by
  let t := (r-l)/(h-l)
  have hd := sub_pos.mpr hne
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ho : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : u*(1-t)^2*((l-r)*M) + t*(1-t)*(((l+u*(h-l))-r)*M) +
      (1-u)*t^2*((h-r)*M) = 0 := by
    have hr : r = l+t*(h-l) := by unfold t; rw [div_mul_cancel₀ _ hd.ne']; ring
    rw [hr]
    ring
  exact he.symm.le.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (mul_nonneg hu (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left hb (mul_nonneg ht (sub_nonneg.mpr ho))))
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg _))))
end
end L128.Universal
#print axioms L128.Universal.quadratic_nodes
