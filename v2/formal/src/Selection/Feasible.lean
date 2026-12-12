import Selection.Kernel

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


variable {k s : ℝ}

theorem atom_coeff {d t : ℝ} (hk : 3 ≤ k) (hs : s ≤ 1) (hd : 0 ≤ d) (he : d ≤ 1)
    (ht : -(k-s)/(k-1) ≤ t) (hu : t ≤ k-s) :
    0 ≤ 1+strength s*(t-(d-s)) ∧ 1+strength s*(t-(d-s)) ≤ k := by
  let L : ℝ := max 3 (5-3*s)
  have hl : 3 ≤ L := le_max_left _ _
  have hh : 5-3*s ≤ L := le_max_right _ _
  have hp : 0 < L := by linarith
  have hn : 0 < k-1 := by linarith
  have hq : (k-1)*(-L) ≤ (k-1)*(2*(t-(d-s))) := by
    linarith only [mul_le_mul_of_nonneg_left hh hn.le,
      mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hs),
      (div_le_iff₀ hn).mp ht,mul_le_mul_of_nonneg_left he hn.le]
  have hr : -(1:ℝ) ≤ 2*(t-(d-s))/L := by
    apply (le_div_iff₀ hp).mpr
    linarith only [le_of_mul_le_mul_left hq hn]
  have hr' : 2*(t-(d-s))/L ≤ k-1 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [mul_le_mul_of_nonneg_left hl hn.le,hk,hu,hd]
  unfold strength
  rw [div_mul_eq_mul_div]
  exact ⟨by linarith only [hr],by linarith only [hr']⟩

theorem Small.ray (h : Small G H k s) (v x : V) :
    ∃ t : ℝ, -(k-s)/(k-1) ≤ t ∧ t ≤ k-s ∧
      displacement G H k s v x = unit H k x*t := by
  have hk : 0 < k-1 := by linarith only [h.hk]
  have hd := h.pos v
  have hs := h.margin
  have hn := (degree_range G h.hn h.hm v).1
  by_cases e : G.Adj v x
  · refine ⟨k-s,(div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hk.le).trans hs.le,
      le_rfl,?_⟩
    have hu : side G H v x = k*unit H k x := by
      rw [recover H h.hp]
      simp only [side,restricted,neighborSites,Set.mem_setOf,if_pos e]
    unfold displacement tilt
    rw [hu]
    field_simp
    ring
  · refine ⟨-(k-s)*weightedDegree G H v/(k-weightedDegree G H v),?_,?_,?_⟩
    · apply (div_le_div_iff₀ hk hd).mpr
      linarith only [mul_le_mul_of_nonneg_left (h.hd v) (mul_nonneg h.hp.le hs.le)]
    · exact (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hn) hd.le).trans hs.le
    · have hu : side G H v x = 0 := by
        simp only [side,restricted,neighborSites,Set.mem_setOf,if_neg e]
      unfold displacement tilt
      rw [hu]
      field_simp
      ring

theorem Small.feasible (h : Small G H k s) (v : V) :
    PhysicalPortion H 1 (atom G H k s v) := by
  refine ⟨?_,h.atom_mass v⟩
  intro x
  obtain ⟨t,ht,hu,he⟩:=h.ray v x
  have hq := atom_coeff h.hk h.range.2 (degree_range G h.hn h.hm x).1 (h.hd x) ht hu
  have hi : atom G H k s v x =
      (1+strength s*(t-(weightedDegree G H x-s)))*unit H k x := by
    unfold atom drift delta
    rw [he]
    ring
  rw [hi]
  exact ⟨mul_nonneg hq.1 (h.norm.1 x),
    (mul_le_mul_of_nonneg_right hq.2 (h.norm.1 x)).trans_eq (recover H h.hp x)⟩

end
end L128.Selection
#print axioms L128.Selection.atom_coeff
#print axioms L128.Selection.Small.ray
#print axioms L128.Selection.Small.feasible
