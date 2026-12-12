import Region.NeighbourCuts

/-! R1, full real-weight statement without an external cut theorem. -/
noncomputable section
open Erdos128
namespace L128
namespace R609

theorem upper_j_branch {y j C u h : ℝ} (hy : 1/2 ≤ y) (hs : y ≤ 11/20)
    (hj : a₀ ≤ j) (hc : 2*j ≤ C)
    (hf : 1/50 < u + d y*C + (d y)^2*j)
    (hN : (y-2/5)/2*C + y*u + 4*(2/25)*j - (2/25)^2*y ≤ h/3) :
    L < h := by
  have hp : 0 < y := by linarith
  have hd := (short_data hy hs).2.1
  have ht : y*(d y)^2 ≤ 1/220 := by
    have he := d_id hp
    have hz : (y-1/2)*d y ≤ (1/20)*(1/11) :=
      mul_le_mul (by linarith) hd (short_data hy hs).1 (by norm_num)
    rw [sq, ← mul_assoc, he]
    linarith
  have hjp : 0 ≤ j := le_trans (by norm_num [a₀]) hj
  have hh : y/50 - (2/25)^2*y + (23/25-y-1/220)*j < h/3 := by
    have hF := mul_lt_mul_of_pos_left hf hp
    have hk := mul_le_mul_of_nonneg_right ht hjp
    have hC := mul_le_mul_of_nonneg_left hc (show 0 ≤ (3/5-y)/2 by linarith)
    have hD := congrArg (fun z : ℝ => z*C) (d_id hp)
    linarith only [hF,hk,hC,hD,hN]
  have hJ := mul_le_mul_of_nonneg_left hj (show 0 ≤ 23/25-y-1/220 by linarith)
  unfold a₀ at hJ
  unfold L
  linarith only [hs,hJ,hh]

theorem without_bcl {y j C u h : ℝ} (hy : 1/2 ≤ y)
    (hj : 2/25*y^2 < j) (hc : 2*j ≤ C) (hu : 0 ≤ u)
    (hk : 0 ≤ y/2-5*j) (hhalf : 1/50 < u + d y*C + (d y)^2*j)
    (hXX : 3*(y-2/5)*C + 6*(y-10*j)*u ≤ h)
    (hN : (y-2/5)/2*C + y*u + 4*(2/25)*j - (2/25)^2*y ≤ h/3) :
    L < h := by
  have hm := mul_nonneg (M_pos hy hj.le).le (sub_nonneg.mpr hc)
  have hb : 0 ≤ 6*(y-10*j) := by linarith
  have hr : H y j + M y j*(C-2*j) ≤ h := by
    have hh := mul_le_mul_of_nonneg_left hhalf.le hb
    unfold H A T M
    linarith only [hh,hXX]
  rcases le_or_gt y (11/20) with hs|hs
  · rcases le_or_gt a₀ j with ha|ha
    · exact upper_j_branch hy hs ha hc hhalf hN
    have ht := (short_data hy hs).2.2.1
    obtain ⟨hid,hjp,he,hL⟩ := short_J hy hs
    have hJ : j < J y := by linarith only [ha,hid,mul_nonneg ht hjp.le]
    have hder : A y + 10*T y*(j+J y) < 0 := by
      linarith only [he,mul_le_mul_of_nonneg_left hJ.le ht]
    have hq := mul_pos_of_neg_of_neg hder (sub_neg.mpr hJ)
    have hl : H y (J y) < H y j := by unfold H; linarith only [hq]
    linarith only [hl,hL,hr,hm]
  rcases le_or_gt y (16/25) with ht|ht
  · linarith only [hr,hm,middle_comparison hs.le ht j]
  · have hC : 2*(2/25*(16/25)^2) < C := by nlinarith only [hj,hc,ht]
    have hl := mul_le_mul_of_nonneg_right (show 3*(16/25-2/5) ≤ 3*(y-2/5) by
      linarith) (show 0 ≤ C by linarith)
    unfold L
    linarith only [hl,hC,hXX,mul_nonneg hb hu]

end R609

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

/-- Every strict obstruction, every oriented maximum cut. No minimality or BCL. -/
theorem r609_floor (tf : TriangleFree G) (hw : PositiveNormalized w) (mc : MaxCut G w S)
    (hy : 1/2 ≤ setMass w S) (ce : StrictCE G w) : 273/5875 < height G w S := by
  have hw' := positiveNormalized_normalized hw
  obtain ⟨hj,hhalf⟩ := ce.profiles hw' hy
  have hk := mc.kappa hw tf ce
  exact R609.without_bcl hy hj (mc.cross hw) (energy_nonneg G (side_nonneg hw' Sᶜ))
    hk hhalf (R609.XX mc hw tf ce hk) (mc.cancel hw tf ce (2/25))

/-- The entire original first region, both endpoints included. -/
theorem region_one (tf : TriangleFree G) (hw : PositiveNormalized w) (mc : MaxCut G w S)
    (hy : 1/2 ≤ setMass w S) (hr : R1 (height G w S)) :
    ∃ f, PhysicalHalf w f ∧ energy G f ≤ 1/50 := by
  by_contra hn
  have ce : StrictCE G w := fun f hf => lt_of_not_ge (fun he => hn ⟨f,hf,he⟩)
  have hl := r609_floor tf hw mc hy ce
  have hu := hr.2
  unfold cap at hu
  linarith only [hl,hu]

end L128
#print axioms L128.r609_floor
#print axioms L128.region_one
