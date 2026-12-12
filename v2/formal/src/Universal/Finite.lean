import Universal.Integral
import Region.RazDensity

/-! No change in the constant. The strict conclusion is stated for n>0.
The weak conclusion also covers the empty graph. -/
namespace L128.Round
open Erdos128
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] {G : SimpleGraph V} {b : ℝ}

theorem finite_strict (hn : 0 < Fintype.card V) (h : HasCheapHalf G (uniform V) b) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.induce (S:Set V)).edgeSet.ncard:ℝ) < b*(Fintype.card V:ℝ)^2 := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨S,hs,hc⟩ := extract G hn hf
  refine ⟨S,hs,hc.trans_lt ?_⟩
  rw [mul_comm b]
  exact mul_lt_mul_of_pos_left he (by positivity)

theorem finite_weak (h : 0 < Fintype.card V → HasHalfAtMost G (uniform V) b) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.induce (S:Set V)).edgeSet.ncard:ℝ) ≤ b*(Fintype.card V:ℝ)^2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn|hn
  · refine ⟨∅,by simp [hn],?_⟩
    rw [← mask_energy]
    simp [hn,mask,energy]
  · obtain ⟨f,hf,he⟩ := h hn
    obtain ⟨S,hs,hc⟩ := extract G hn hf
    refine ⟨S,hs,hc.trans ?_⟩
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem finite_target (h : 0 < Fintype.card V → HasHalfAtMost G (uniform V) (1/50)) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50*(G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S,hs,hh⟩ := finite_weak h
  refine ⟨S,by simpa using hs,?_⟩
  exact_mod_cast (show 50*((G.induce (S:Set V)).edgeSet.ncard:ℝ) ≤ (Fintype.card V:ℝ)^2 by
    linarith only [hh])

theorem uniform_energy (G : SimpleGraph V) :
    energy G (uniform V) = (1/(Fintype.card V:ℝ))^2 * (G.edgeSet.ncard:ℝ) := by
  have he : uniform V = (fun v => (1/(Fintype.card V:ℝ))*mask Finset.univ v) := by
    funext v
    simp [uniform,mask]
  rw [he,energy_scale,mask_energy]
  congr 2
  have h := OMA.two_mul_induce G Finset.univ
  have g := OMA.deg_sum_univ G
  omega

theorem finite_razborov (tf : TriangleFree G)
    (hd : 2*(G.edgeSet.ncard:ℝ) ≤ (33-Real.sqrt 161)/116 * (Fintype.card V:ℝ)^2) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50*(G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  apply finite_target
  intro hn
  apply sparse_halves tf (normalized hn)
  rw [uniform_energy G]
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  convert hd using 1
  field_simp

end
end L128.Round
#print axioms L128.Round.finite_strict
#print axioms L128.Round.finite_target
#print axioms L128.Round.finite_razborov
