import Erdos128.Definitions
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

/-- Restriction of a real capacity vector to a vertex set, without changing its weights. -/
def restricted (w : V → ℝ) (S : Set V) : V → ℝ := by
  classical
  exact fun v => if v ∈ S then w v else 0

/-- Polarized edge energy. For disjoint restrictions it is the original cut cost. -/
def interaction (G : SimpleGraph V) (f g : V → ℝ) : ℝ := by
  classical
  exact (∑ u, ∑ v, if G.Adj u v then f u * g v + g u * f v else 0) / 2

theorem energy_affine (G : SimpleGraph V) (g h : V → ℝ) (c : ℝ) :
    energy G (fun v => g v + c * h v) =
      energy G g + c * interaction G g h + c ^ 2 * energy G h := by
  classical
  have hpoint (u v : V) :
      (if G.Adj u v then (g u + c * h u) * (g v + c * h v) else 0) =
        (if G.Adj u v then g u * g v else 0) +
        c * (if G.Adj u v then g u * h v + h u * g v else 0) +
        c ^ 2 * (if G.Adj u v then h u * h v else 0) := by
    split_ifs <;> ring
  simp only [energy, interaction, hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem energy_partition (G : SimpleGraph V) (w : V → ℝ) (S : Set V) :
    energy G w = energy G (restricted w Sᶜ) +
      interaction G (restricted w Sᶜ) (restricted w S) + energy G (restricted w S) := by
  classical
  have hsum : (fun v => restricted w Sᶜ v + (1 : ℝ) * restricted w S v) = w := by
    funext v
    by_cases hv : v ∈ S <;> simp [restricted, hv]
  have h := energy_affine G (restricted w Sᶜ) (restricted w S) 1
  rw [hsum] at h
  simpa only [one_mul, one_pow] using h

def cutHalf1 (w : V → ℝ) (S : Set V) (z : ℝ) : V → ℝ :=
  fun v => (1 / (1 + z)) * restricted w S v

def cutHalf2 (w : V → ℝ) (S : Set V) (z : ℝ) : V → ℝ :=
  fun v => restricted w Sᶜ v + (1 - 1 / (1 + z)) * restricted w S v

theorem cutHalf1_feasible {w : V → ℝ} (hw : Normalized w) (S : Set V)
    (z : ℝ) (hz : 0 ≤ z) (hS : ∑ v, restricted w S v = (1 + z) / 2) :
    PhysicalHalf w (cutHalf1 w S z) := by
  classical
  have hd : 0 < 1 + z := by linarith
  have hq0 : 0 ≤ (1 : ℝ) / (1 + z) := le_of_lt (one_div_pos.mpr hd)
  have hq1 : (1 : ℝ) / (1 + z) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  constructor
  · intro v
    by_cases hv : v ∈ S
    · simp only [cutHalf1, restricted, if_pos hv]
      constructor
      · exact mul_nonneg hq0 (hw.1 v)
      · nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (hw.1 v)]
    · simp only [cutHalf1, restricted, if_neg hv, mul_zero]
      exact ⟨le_rfl, hw.1 v⟩
  · simp only [cutHalf1, ← Finset.mul_sum]
    rw [hS]
    field_simp [ne_of_gt hd]

theorem cutHalf2_feasible {w : V → ℝ} (hw : Normalized w) (S : Set V)
    (z : ℝ) (hz : 0 ≤ z) (hS : ∑ v, restricted w S v = (1 + z) / 2) :
    PhysicalHalf w (cutHalf2 w S z) := by
  classical
  have hd : 0 < 1 + z := by linarith
  have hq0 : 0 ≤ (1 : ℝ) / (1 + z) := le_of_lt (one_div_pos.mpr hd)
  have hq1 : (1 : ℝ) / (1 + z) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hsum : (∑ v, restricted w S v) + (∑ v, restricted w Sᶜ v) = 1 := by
    rw [← Finset.sum_add_distrib, ← hw.2]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ S <;> simp [restricted, hv]
  have hSc : ∑ v, restricted w Sᶜ v = 1 - (1 + z) / 2 := by
    linarith
  constructor
  · intro v
    by_cases hv : v ∈ S
    · simp only [cutHalf2, restricted, Set.mem_compl_iff, hv, not_true_eq_false,
        if_false, if_true, zero_add]
      constructor
      · exact mul_nonneg (sub_nonneg.mpr hq1) (hw.1 v)
      · nlinarith [mul_nonneg hq0 (hw.1 v)]
    · simpa only [cutHalf2, restricted, Set.mem_compl_iff, hv, not_false_eq_true,
        if_false, if_true, mul_zero, add_zero] using And.intro (hw.1 v) (le_refl (w v))
  · simp only [cutHalf2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hSc, hS]
    field_simp [ne_of_gt hd]
    ring

/-- Exact mean cost of the two physical halves of this original cut. -/
theorem cut_average_energy (G : SimpleGraph V) (w : V → ℝ) (S : Set V)
    (z : ℝ) (hz : 0 ≤ z) :
    (1 - (1 / (1 + z)) / 2) * energy G (cutHalf1 w S z) +
      ((1 / (1 + z)) / 2) * energy G (cutHalf2 w S z) =
      ((energy G (restricted w S) + energy G (restricted w Sᶜ)) + z * energy G w) /
        (2 * (1 + z) ^ 2) := by
  have hd : 0 < 1 + z := by linarith
  unfold cutHalf1 cutHalf2
  rw [energy_scale, energy_affine, energy_partition G w S]
  field_simp [ne_of_gt hd]
  ring

theorem one_of_two_le_mix (A B q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    A ≤ (1 - q) * A + q * B ∨ B ≤ (1 - q) * A + q * B := by
  by_cases hAB : A ≤ B
  · left
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hAB)]
  · right
    have hBA : B ≤ A := le_of_lt (lt_of_not_ge hAB)
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hBA)]

/-- Physical cut-to-half bound for any finite simple graph. No minimum-cut,
triangle-free, positivity-of-each-weight, or reweighting assumption is used. -/
theorem exists_half_from_cut (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (S : Set V) (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1)
    (hS : ∑ v, restricted w S v = (1 + z) / 2) :
    ∃ f, PhysicalHalf w f ∧ energy G f ≤
      ((energy G (restricted w S) + energy G (restricted w Sᶜ)) + z * energy G w) /
        (2 * (1 + z) ^ 2) := by
  have hd : 0 < 1 + z := by linarith [hz.1]
  have hq0 : 0 ≤ ((1 : ℝ) / (1 + z)) / 2 :=
    div_nonneg (le_of_lt (one_div_pos.mpr hd)) (by norm_num)
  have hq1 : ((1 : ℝ) / (1 + z)) / 2 ≤ 1 := by
    have h : (1 : ℝ) / (1 + z) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith [hz.1])
    linarith
  have hmean := cut_average_energy G w S z hz.1
  rcases one_of_two_le_mix (energy G (cutHalf1 w S z))
    (energy G (cutHalf2 w S z)) ((1 / (1 + z)) / 2) hq0 hq1 with h | h
  · exact ⟨cutHalf1 w S z, cutHalf1_feasible hw S z hz.1 hS, h.trans_eq hmean⟩
  · exact ⟨cutHalf2 w S z, cutHalf2_feasible hw S z hz.1 hS, h.trans_eq hmean⟩

end Erdos128
