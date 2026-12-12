import Selection.Minor

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {z : ℝ} {μ : V → ℝ}

theorem mass_max (f : V → ℝ) (hm : ∑ v,H v=M) (hp : 0 < M) :
    ∃ v, ∀ u,f u ≤ f v := by
  have hn : (univ : Finset V).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hm
    exact hp.ne hm
  obtain ⟨v,_,hv⟩ := exists_max_image univ f hn
  exact ⟨v,fun u=>hv u (mem_univ _)⟩

theorem majority (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hμ : Normalized μ) (hz : 1/2 ≤ z) (hu : z ≤ 1) :
    Model G μ z z (8*z^3/27) := by
  obtain ⟨v,hv⟩ := mass_max (weightedDegree G μ) hμ.2 one_pos
  let a := weightedDegree G μ v
  have hs := neigh_split tf hμ.1 hμ.2 v
  have hm : a+(1-a)=1 := by ring
  rcases le_total z a with ha|ha
  · apply (large_neighbourhood tf hs hm hz ha).weaken
    linarith only [show 0 ≤ z^3 by have : 0 ≤ z := by linarith
                                   positivity]
  have ho : Model G μ z z ((2*z-1)*energy G μ+(1-z)^2/8) := by
    have hc := complement (thin_half bcl tf hμ.1 hμ.2 one_pos (sub_nonneg.mpr hu)
      (by linarith only [hz])) hμ.2
    rw [div_one,show 1-(1-z)=z by ring, show 1-2*(1-z)=2*z-1 by ring] at hc
    exact hc
  have hb : 0 ≤ 2*z-1 := by linarith
  have ht := weighted_mantel_normalized G tf hμ
  have eps := minor_endpoints hz hu
  rcases le_total a (1-z) with hd|hd
  · apply ho.weaken
    have he : 2*energy G μ ≤ a := density_le hμ hv
    linarith only [eps.1,mul_le_mul_of_nonneg_left (he.trans hd) hb]
  rcases le_total (energy G μ) (49/256) with hc|hc
  · apply ho.weaken
    linarith only [eps.2.1,mul_le_mul_of_nonneg_left hc hb]
  rcases hu.lt_or_eq with hh|hh
  · have hpos := sub_pos.mpr hh
    have hr : 1-z ≤ 1-a := sub_le_sub_left ha _
    apply (hs.omit hm hpos hd hr).weaken
    apply exterior_bound hz hu (hpos.trans_le hr) hc ht
    rw [show 1-(1-a) = a by ring]
    exact hs.upper hv
  · apply ho.weaken
    subst z
    linarith only [ht]

end
end L128.Selection
#print axioms L128.Selection.mass_max
#print axioms L128.Selection.majority
