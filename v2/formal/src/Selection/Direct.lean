import Selection.UnitData
import Selection.ThirdGap

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {k s : ℝ}

theorem scaled_cost {c : ℝ} (hp : 0 < k) (hc : 2*k*c ≤ 16/27) : c ≤ 8/(27*k) := by
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hc]

theorem UnitData.by_half (h : UnitData G H k s) (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hl : 2 ≤ k) (hu : k ≤ 7/3) : Model G H 1 (1/k) (8/(27*k)) := by
  apply (thin_half bcl tf h.hn h.hm h.hp zero_le_one (by linarith only [hl])).weaken
  apply scaled_cost h.hp
  linarith only [hu]

def thirdCharge (k s : ℝ) := (1-(k-1)^2/4)*s+k*(k-1)^2/24

theorem third_charge_le (hl : 7/3 ≤ k) (hu : k ≤ 3) (hs : s ≤ 1)
    (h : s ≤ k/3-1/24 ∨ 11/4 ≤ k) : thirdCharge k s < 16/27 := by
  have hp : 0 ≤ 1-(k-1)^2/4 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+k by linarith)]
  unfold thirdCharge
  rcases le_total (11/4) k with hk|hk
  · linarith only [third_gap_high k hk hu,mul_le_mul_of_nonneg_left hs hp]
  · have hh : s ≤ k/3-1/24 ∨ k=11/4 := by
      exact h.imp_right fun h' => le_antisymm hk h'
    rcases hh with hh|hh
    · linarith only [third_gap_low k hl hk,mul_le_mul_of_nonneg_left hh hp]
    · linarith only [third_gap_high k hh.ge hu,mul_le_mul_of_nonneg_left hs hp]

theorem UnitData.by_third (h : UnitData G H k s) (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hl : 7/3 ≤ k) (hu : k ≤ 3) (hs : s ≤ k/3-1/24 ∨ 11/4 ≤ k) :
    Model G H 1 (1/k) (8/(27*k)) := by
  have hp := h.hp
  let p := (3-k)/(2*k)
  have hlo : 0 ≤ p := div_nonneg (sub_nonneg.mpr hu) (by positivity)
  have hhi : p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hl])
  have hw := affine (third bcl tf h.hn h.hm hp) h.hm p (1-p) hlo hhi
    (by linarith) (by linarith)
  rw [show p*k+(1-p)*(k/3)=1 by unfold p; field_simp; ring,
    show p+(1-p)*(1/3)=1/k by unfold p; field_simp; ring] at hw
  apply hw.weaken
  apply scaled_cost hp
  apply le_trans _ (third_charge_le hl hu h.range.2 hs).le
  apply le_of_eq
  rw [show energy G H = k*s/2 by linarith only [h.he]]
  unfold p thirdCharge
  field_simp
  ring

end
end L128.Selection
#print axioms L128.Selection.scaled_cost
#print axioms L128.Selection.UnitData.by_half
#print axioms L128.Selection.third_charge_le
#print axioms L128.Selection.UnitData.by_third
