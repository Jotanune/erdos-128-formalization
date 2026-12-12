import Erdos128.IndependentCompletion
import Erdos128.MixedMoment

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

def cutInternalEnergy (G : SimpleGraph V) (w : V → ℝ) (X : Set V) : ℝ :=
  energy G (restricted w X) + energy G (restricted w Xᶜ)

def IsMinimumInternalCut (G : SimpleGraph V) (w : V → ℝ) (X : Set V) : Prop :=
  ∀ S : Set V, cutInternalEnergy G w X ≤ cutInternalEnergy G w S

theorem minimum_internal_cut_exists (G : SimpleGraph V) (w : V → ℝ) :
    ∃ X : Set V, IsMinimumInternalCut G w X := by
  obtain ⟨X, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Set V))
    (fun S => cutInternalEnergy G w S) ⟨∅, Finset.mem_univ _⟩
  exact ⟨X, fun S => hmin S (Finset.mem_univ _)⟩

theorem cutInternalEnergy_complement (G : SimpleGraph V) (w : V → ℝ) (X : Set V) :
    cutInternalEnergy G w Xᶜ = cutInternalEnergy G w X := by
  simp only [cutInternalEnergy, compl_compl]
  ring

theorem ordered_minimum_internal_cut_exists (G : SimpleGraph V) (w : V → ℝ) :
    ∃ X : Set V, IsMinimumInternalCut G w X ∧ setMass w X ≤ setMass w Xᶜ := by
  obtain ⟨X, hX⟩ := minimum_internal_cut_exists G w
  by_cases hm : setMass w X ≤ setMass w Xᶜ
  · exact ⟨X, hX, hm⟩
  · refine ⟨Xᶜ, ?_, ?_⟩
    · intro S
      rw [cutInternalEnergy_complement]
      exact hX S
    · simpa only [compl_compl] using le_of_lt (lt_of_not_ge hm)

theorem cut_add_vertex_identity (G : SimpleGraph V) (w : V → ℝ) (X : Set V)
    (v : V) (hv : v ∉ X) :
    cutInternalEnergy G w (insert v X) = cutInternalEnergy G w X +
      w v * (crossDegree G w X v - crossDegree G w Xᶜ v) := by
  have hX : restricted w (insert v X) = addAt (restricted w X) v (w v) := by
    funext u
    by_cases hu : u = v
    · subst u
      simp [restricted, addAt, singleMass, hv]
    · simp [restricted, addAt, singleMass, hu]
  have hY : restricted w (insert v X)ᶜ = addAt (restricted w Xᶜ) v (-w v) := by
    funext u
    by_cases hu : u = v
    · subst u
      simp [restricted, addAt, singleMass, hv]
    · simp [restricted, addAt, singleMass, hu]
  unfold cutInternalEnergy
  rw [hX, hY, energy_addAt, energy_addAt, degree_restricted, degree_restricted]
  ring

/-- The local optimal-cut inequality, on vertices of positive original mass. -/
theorem optimal_cut_local_degree (G : SimpleGraph V) (w : V → ℝ) (X : Set V)
    (hmin : IsMinimumInternalCut G w X) (v : V) (hv : v ∉ X) (hwv : 0 < w v) :
    crossDegree G w Xᶜ v ≤ crossDegree G w X v := by
  have h := hmin (insert v X)
  rw [cut_add_vertex_identity G w X v hv] at h
  have hm : w v * crossDegree G w Xᶜ v ≤ w v * crossDegree G w X v := by nlinarith only [h]
  exact (mul_le_mul_left hwv).mp hm

theorem optimal_cut_normalized_degree (G : SimpleGraph V) (w : V → ℝ) (X : Set V)
    (hmin : IsMinimumInternalCut G w X) (hy : 0 < setMass w Xᶜ)
    (v : V) (hv : v ∉ X) (hwv : 0 < w v) :
    weightedDegree G (normalizedOn w Xᶜ) v ≤ crossDegree G w X v / setMass w Xᶜ := by
  rw [degree_normalizedOn]
  exact div_le_div_of_nonneg_right (optimal_cut_local_degree G w X hmin v hv hwv) hy.le

theorem restricted_physical_half {w : V → ℝ} (hw : Normalized w) (S : Set V)
    (hm : setMass w S = (1 : ℝ) / 2) : PhysicalHalf w (restricted w S) := by
  constructor
  · intro v
    by_cases hv : v ∈ S
    · simpa [restricted, hv] using And.intro (hw.1 v) (le_refl (w v))
    · simp [restricted, hv, hw.1 v]
  · exact hm

/-- The large-side profile has a strict numerical margin at the outer boundary. -/
theorem proportional_large_side_cheap (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (S : Set V) (hm : (2 : ℝ) / 3 ≤ setMass w S)
    (hE : energy G (restricted w S) ≤ (2 : ℝ) / 47) :
    ∃ f, PhysicalHalf w f ∧ energy G f < (49 : ℝ) / 2000 := by
  obtain ⟨f, hf, he⟩ := proportional_set_half G hw S (by linarith)
  have hm0 : 0 < setMass w S := by linarith
  have hden : 0 < 4 * (setMass w S) ^ 2 := by positivity
  have hc : energy G f ≤ (9 : ℝ) / 376 := by
    rw [he]
    apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg (setMass w S - 2 / 3)]
  refine ⟨f, hf, lt_of_le_of_lt hc ?_⟩
  norm_num

theorem small_side_cut_cheap (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (X : Set V) (hx : setMass w X ≤ (1 : ℝ) / 3)
    (hi : cutInternalEnergy G w X ≤ (2 : ℝ) / 47) :
    ∃ f, PhysicalHalf w f ∧ energy G f < (49 : ℝ) / 2000 := by
  have hy : (2 : ℝ) / 3 ≤ setMass w Xᶜ := by rw [setMass_complement hw X]; linarith
  have hXnn : 0 ≤ energy G (restricted w X) := energy_nonneg G (by
    intro v
    by_cases hv : v ∈ X <;> simp [restricted, hv, hw.1 v])
  have hj : energy G (restricted w Xᶜ) ≤ (2 : ℝ) / 47 := by
    unfold cutInternalEnergy at hi
    linarith
  exact proportional_large_side_cheap G hw Xᶜ hy hj

theorem balanced_cut_cheap (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (X : Set V) (hx : setMass w X = (1 : ℝ) / 2)
    (hi : cutInternalEnergy G w X ≤ (2 : ℝ) / 47) :
    ∃ f, PhysicalHalf w f ∧ energy G f < (49 : ℝ) / 2000 := by
  have hy : setMass w Xᶜ = (1 : ℝ) / 2 := by rw [setMass_complement hw X, hx]; norm_num
  unfold cutInternalEnergy at hi
  rcases le_total (energy G (restricted w X)) (energy G (restricted w Xᶜ)) with h | h
  · refine ⟨restricted w X, restricted_physical_half hw X hx, ?_⟩
    nlinarith only [h, hi]
  · refine ⟨restricted w Xᶜ, restricted_physical_half hw Xᶜ hy, ?_⟩
    nlinarith only [h, hi]

theorem obstructed_cut_mass_gt_third (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (hNo : NoCheapHalf G w ((49 : ℝ) / 2000)) (X : Set V)
    (hi : cutInternalEnergy G w X ≤ (2 : ℝ) / 47) :
    (1 : ℝ) / 3 < setMass w X := by
  by_contra hn
  obtain ⟨f, hf, he⟩ := small_side_cut_cheap G hw X (le_of_not_gt hn) hi
  have h := hNo f hf
  linarith

theorem obstructed_cut_mass_lt_half (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (hNo : NoCheapHalf G w ((49 : ℝ) / 2000)) (X : Set V)
    (horder : setMass w X ≤ setMass w Xᶜ) (hi : cutInternalEnergy G w X ≤ (2 : ℝ) / 47) :
    setMass w X < (1 : ℝ) / 2 := by
  have hx : setMass w X ≤ (1 : ℝ) / 2 := by rw [setMass_complement hw X] at horder; linarith
  rcases lt_or_eq_of_le hx with h | h
  · exact h
  · obtain ⟨f, hf, he⟩ := balanced_cut_cheap G hw X h hi
    have hn := hNo f hf
    linarith

/-- Exact closed-interval energy coordinate, including a zero-width interval. -/
theorem energy_interval_coordinate (lo j hi : ℝ) (hl : lo ≤ j) (hu : j ≤ hi) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ j = (1 - z) * lo + z * hi := by
  by_cases he : lo = hi
  · have hj : j = lo := le_antisymm (by simpa [he] using hu) hl
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    simp [hj]
  · have hd : 0 < hi - lo := by
      have hle : lo ≤ hi := le_trans hl hu
      have hlt : lo < hi := lt_of_le_of_ne hle he
      linarith
    refine ⟨(j - lo) / (hi - lo), div_nonneg (sub_nonneg.mpr hl) hd.le, ?_, ?_⟩
    · exact (div_le_one hd).mpr (by linarith)
    · field_simp [ne_of_gt hd]
      ring

theorem upper_cut_mass_gap_positive (x : ℝ) (hl : (23 : ℝ) / 50 ≤ x) (hu : x ≤ 1 / 2) :
    0 < 4 * ((49 : ℝ) / 2000) * (1 - x) ^ 2 + 49 / 2000 - 2 / 47 - completionPsi x := by
  have hx : ¬ x ≤ (3 : ℝ) / 8 := by linarith
  simp only [completionPsi, if_neg hx, if_pos hu]
  have hid : 4 * ((49 : ℝ) / 2000) * (1 - x) ^ 2 + 49 / 2000 - 2 / 47 -
      x * (1 / 2 - x) / 2 =
      38881 / 29375000 + (651 / 6250) * (x - 23 / 50) + (299 / 500) * (x - 23 / 50) ^ 2 := by ring
  rw [hid]
  have h1 : 0 ≤ (651 / 6250 : ℝ) * (x - 23 / 50) := mul_nonneg (by norm_num) (sub_nonneg.mpr hl)
  have h2 : 0 ≤ (299 / 500 : ℝ) * (x - 23 / 50) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  nlinarith only [h1, h2]

end Erdos128

#print axioms Erdos128.cut_add_vertex_identity
#print axioms Erdos128.ordered_minimum_internal_cut_exists
#print axioms Erdos128.optimal_cut_local_degree
#print axioms Erdos128.optimal_cut_normalized_degree
#print axioms Erdos128.proportional_large_side_cheap
#print axioms Erdos128.small_side_cut_cheap
#print axioms Erdos128.balanced_cut_cheap
#print axioms Erdos128.obstructed_cut_mass_gt_third
#print axioms Erdos128.obstructed_cut_mass_lt_half
#print axioms Erdos128.energy_interval_coordinate
#print axioms Erdos128.upper_cut_mass_gap_positive
