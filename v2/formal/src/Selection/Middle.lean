import Selection.Charges

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


variable {k s : ℝ}

theorem UnitData.by_neighbour (h : UnitData G H k s) (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hl : 7/3 ≤ k) (hu : k ≤ 11/4) (hs : k/3-1/24 ≤ s) :
    Model G H 1 (1/k) (8/(27*k)) := by
  obtain ⟨A,B,a,hab,ha,hd,he⟩ := h.parts tf
  let p := (1-a)/(k-a)
  have hn : 0 < k-a := by linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr ha) hn.le
  have hi : p ≤ 1 := (div_le_one hn).mpr (by linarith only [hl])
  have hm : p*(k-a) = 1-a := div_mul_cancel₀ _ hn.ne'
  have hf := hab.portion (x:=1) zero_le_one le_rfl hp hi (c:=1) (by linarith only [hm])
  have hq := hab.portion (x:=0) le_rfl zero_le_one (sub_nonneg.mpr hi) (sub_le_self 1 hp)
    (c:=k-1) (by linarith only [hm])
  have hres (v : V) : (1*A v+p*B v)+(0*A v+(1-p)*B v)=H v := by
    rw [←hab.join v]
    ring
  have hlo : 0 < k-1 := by linarith only [hl]
  have hw := complement (thin_half bcl tf (fun v=>(hq.1 v).1) hq.2 hlo
    (show 0 ≤ k-1-1 by linarith only [hl]) (by linarith only [hu])) hq.2
  rw [show k-1-(k-1-1)=1 by ring, show 1-(k-1-1)/(k-1)=1/(k-1) by field_simp] at hw
  apply (combine hf zero_lt_one (show 1 < k by linarith only [hl]) hres hw).weaken
  apply scaled_cost h.hp
  rw [hab.cost,hab.cost,show energy G B = energy G H-interaction G A B by
    linarith only [hab.total],blend_cost h.hp hlo h.he (show p=(1-a)/(k-a) by rfl)]
  exact (charge_limit hl hu hs h.range.2 ha hd he).le

theorem middle (h : UnitData G H k s) (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hl : 2 ≤ k) (hu : k ≤ 3) : Model G H 1 (1/k) (8/(27*k)) := by
  rcases le_total k (7/3) with t|t
  · exact h.by_half bcl tf hl t
  by_cases r : s ≤ k/3-1/24 ∨ 11/4 ≤ k
  · exact h.by_third bcl tf t hu r
  · push_neg at r
    exact h.by_neighbour bcl tf t r.2.le r.1.le

end
end L128.Selection
#print axioms L128.Selection.UnitData.by_neighbour
#print axioms L128.Selection.middle
