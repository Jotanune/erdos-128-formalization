import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators

noncomputable section

namespace SparseHalfSuite.ShoreCalculus

variable {V : Type*} [Fintype V]

/-- No triangle, for the actual finite simple graph, without regularity assumptions. -/
def TriangleFree (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a

/-- Real nonnegative vertex capacities, total mass exactly one. -/
def Normalized (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1

/-- Positive weights used in the project's universal theorem. -/
def PositiveNormalized (w : V → ℝ) : Prop :=
  (∀ v, 0 < w v) ∧ ∑ v, w v = 1

/-- Continuous physical half: real occupancies and exact quota, not vertex subsets. -/
def PhysicalHalf (w f : V → ℝ) : Prop :=
  (∀ v, 0 ≤ f v ∧ f v ≤ w v) ∧ ∑ v, f v = (1 : ℝ) / 2

/-- Half the ordered adjacency sum; every undirected edge occurs exactly once. -/
def energy (G : SimpleGraph V) (f : V → ℝ) : ℝ := by
  classical
  exact (∑ u, ∑ v, if G.Adj u v then f u * f v else 0) / 2

/-- Existence formulation of a strict sparse-half bound, with real weights. -/
def HasCheapHalf (G : SimpleGraph V) (w : V → ℝ) (T : ℝ) : Prop :=
  ∃ f : V → ℝ, PhysicalHalf w f ∧ energy G f < T

/-- Weak existence bound. At T=1/50 this is the original weighted goal's
conclusion; triangle-freeness and positive normalization remain its hypotheses. -/
def HasHalfAtMost (G : SimpleGraph V) (w : V → ℝ) (T : ℝ) : Prop :=
  ∃ f : V → ℝ, PhysicalHalf w f ∧ energy G f ≤ T

theorem hasCheapHalf_hasHalfAtMost (G : SimpleGraph V) (w : V → ℝ) (T : ℝ)
    (h : HasCheapHalf G w T) : HasHalfAtMost G w T := by
  rcases h with ⟨f, hf, he⟩
  exact ⟨f, hf, le_of_lt he⟩

def proportionalHalf (w : V → ℝ) : V → ℝ := fun v => w v / 2

/-- An auxiliary vertex order picks one orientation of each undirected edge. -/
def upperEnergy [LinearOrder V] (G : SimpleGraph V) (f : V → ℝ) : ℝ := by
  classical
  exact ∑ u, ∑ v, if u < v ∧ G.Adj u v then f u * f v else 0

/-- The definition by half the ordered sum counts each undirected edge once,
as witnessed by the sum over the unique increasing orientation. -/
theorem energy_eq_upperEnergy [LinearOrder V] (G : SimpleGraph V) (f : V → ℝ) :
    energy G f = upperEnergy G f := by
  classical
  have hpoint (u v : V) :
      (if G.Adj u v then f u * f v else 0) =
        (if u < v ∧ G.Adj u v then f u * f v else 0) +
        (if v < u ∧ G.Adj v u then f v * f u else 0) := by
    rcases lt_trichotomy u v with h | h | h
    · have hn : ¬ v < u := not_lt_of_ge (le_of_lt h)
      simp [h, hn]
    · subst v
      simp
    · have hn : ¬ u < v := not_lt_of_ge (le_of_lt h)
      simp [h, hn, ← G.adj_comm u v, mul_comm]
  have hsum : (∑ u, ∑ v, if G.Adj u v then f u * f v else 0) =
      upperEnergy G f + upperEnergy G f := by
    simp only [hpoint, Finset.sum_add_distrib]
    unfold upperEnergy
    congr 1
    exact Finset.sum_comm
  unfold energy
  rw [hsum]
  ring

theorem positiveNormalized_normalized {w : V → ℝ} (hw : PositiveNormalized w) :
    Normalized w :=
  ⟨fun v => le_of_lt (hw.1 v), hw.2⟩

theorem proportionalHalf_feasible {w : V → ℝ} (hw : Normalized w) :
    PhysicalHalf w (proportionalHalf w) := by
  constructor
  · intro v
    dsimp [proportionalHalf]
    constructor <;> linarith [hw.1 v]
  · simp only [proportionalHalf, ← Finset.sum_div, hw.2]

theorem physicalHalf_nonempty {w : V → ℝ} (hw : Normalized w) :
    ∃ f, PhysicalHalf w f :=
  ⟨proportionalHalf w, proportionalHalf_feasible hw⟩

theorem energy_scale (G : SimpleGraph V) (f : V → ℝ) (c : ℝ) :
    energy G (fun v => c * f v) = c ^ 2 * energy G f := by
  classical
  have hpoint (u v : V) :
      (if G.Adj u v then (c * f u) * (c * f v) else 0) =
        c ^ 2 * (if G.Adj u v then f u * f v else 0) := by
    split_ifs <;> ring
  simp only [energy, hpoint, ← Finset.mul_sum]
  ring

theorem energy_proportionalHalf (G : SimpleGraph V) (w : V → ℝ) :
    energy G (proportionalHalf w) = energy G w / 4 := by
  have hf : proportionalHalf w = fun v => (1 / 2 : ℝ) * w v := by
    funext v
    simp [proportionalHalf, div_eq_mul_inv, mul_comm]
  rw [hf, energy_scale]
  ring

theorem energy_nonneg (G : SimpleGraph V) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    0 ≤ energy G f := by
  classical
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro u _
  apply Finset.sum_nonneg
  intro v _
  split_ifs
  · exact mul_nonneg (hf u) (hf v)
  · exact le_rfl

theorem energy_mono (G : SimpleGraph V) {f g : V → ℝ}
    (hf : ∀ v, 0 ≤ f v) (hfg : ∀ v, f v ≤ g v) : energy G f ≤ energy G g := by
  classical
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  split_ifs
  · exact mul_le_mul (hfg u) (hfg v) (hf v) (le_trans (hf u) (hfg u))
  · exact le_rfl

theorem energy_le_half_mass_sq (G : SimpleGraph V) {f : V → ℝ}
    (hf : ∀ v, 0 ≤ f v) : energy G f ≤ (∑ v, f v) ^ 2 / 2 := by
  classical
  have hsum : (∑ u, ∑ v, if G.Adj u v then f u * f v else 0) ≤
      ∑ u, ∑ v, f u * f v := by
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hf u) (hf v)
  have hprod : (∑ u, ∑ v, f u * f v) = (∑ v, f v) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [hprod] at hsum
  exact div_le_div_of_nonneg_right hsum (by norm_num)

theorem physicalHalf_energy_le_one_eighth (G : SimpleGraph V) {w f : V → ℝ}
    (hf : PhysicalHalf w f) : energy G f ≤ (1 : ℝ) / 8 := by
  have he := energy_le_half_mass_sq G (fun v => (hf.1 v).1)
  rw [hf.2] at he
  norm_num at he ⊢
  exact he

end SparseHalfSuite.ShoreCalculus

#print axioms SparseHalfSuite.ShoreCalculus.hasCheapHalf_hasHalfAtMost
#print axioms SparseHalfSuite.ShoreCalculus.energy_eq_upperEnergy
#print axioms SparseHalfSuite.ShoreCalculus.positiveNormalized_normalized
#print axioms SparseHalfSuite.ShoreCalculus.proportionalHalf_feasible
#print axioms SparseHalfSuite.ShoreCalculus.physicalHalf_nonempty
#print axioms SparseHalfSuite.ShoreCalculus.energy_scale
#print axioms SparseHalfSuite.ShoreCalculus.energy_proportionalHalf
#print axioms SparseHalfSuite.ShoreCalculus.energy_nonneg
#print axioms SparseHalfSuite.ShoreCalculus.energy_mono
#print axioms SparseHalfSuite.ShoreCalculus.energy_le_half_mass_sq
#print axioms SparseHalfSuite.ShoreCalculus.physicalHalf_energy_le_one_eighth
