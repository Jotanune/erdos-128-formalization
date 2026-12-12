import Erdos128.OriginalMoment

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

/-- Internal edge energy of a split of each independent twin class. -/
def fractionalCutCost (G : SimpleGraph V) (w z : V → ℝ) : ℝ :=
  energy G z + energy G (fun v => w v - z v)

def coordinateVector (v : V) (t : ℝ) : V → ℝ :=
  fun u => if u = v then t else 0

theorem coordinateVector_energy (G : SimpleGraph V) (v : V) (t : ℝ) :
    energy G (coordinateVector v t) = 0 := by
  classical
  have hz : (∑ u, ∑ a, if G.Adj u a then
      coordinateVector v t u * coordinateVector v t a else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro a _
    by_cases hu : u = v
    · subst u
      by_cases ha : a = v
      · subst a
        simp
      · simp [coordinateVector, ha]
    · simp [coordinateVector, hu]
  unfold energy
  rw [hz]
  norm_num

theorem energy_update_coordinate (G : SimpleGraph V) (f : V → ℝ) (v : V) (t : ℝ) :
    energy G (Function.update f v t) =
      energy G f + (t - f v) * weightedDegree G f v := by
  classical
  have he : Function.update f v t =
      fun u => f u + (t - f v) * coordinateVector v 1 u := by
    funext u
    by_cases hu : u = v
    · subst u
      simp [coordinateVector]
    · simp [Function.update_of_ne hu, coordinateVector, hu]
  rw [he, energy_affine, coordinateVector_energy, mul_zero, add_zero,
    interaction_eq_degree_sum]
  simp [coordinateVector]

theorem fractionalCutCost_update (G : SimpleGraph V) (w z : V → ℝ)
    (v : V) (t : ℝ) :
    fractionalCutCost G w (Function.update z v t) = fractionalCutCost G w z +
      (t - z v) * (weightedDegree G z v -
        weightedDegree G (fun u => w u - z u) v) := by
  classical
  have hc : (fun u => w u - Function.update z v t u) =
      Function.update (fun u => w u - z u) v (w v - t) := by
    funext u
    by_cases hu : u = v
    · subst u
      simp
    · simp [Function.update_of_ne hu]
  unfold fractionalCutCost
  rw [hc, energy_update_coordinate, energy_update_coordinate]
  ring

/-- Multi-affinity makes at least one endpoint no more expensive. -/
theorem fractionalCutCost_endpoint (G : SimpleGraph V) (w z : V → ℝ)
    (hz : ∀ v, 0 ≤ z v ∧ z v ≤ w v) (v : V) :
    ∃ t, (t = 0 ∨ t = w v) ∧
      fractionalCutCost G w (Function.update z v t) ≤ fractionalCutCost G w z := by
  classical
  let s := weightedDegree G z v - weightedDegree G (fun u => w u - z u) v
  by_cases hs : 0 ≤ s
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [fractionalCutCost_update]
    have hp : (0 - z v) * s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [(hz v).1]) hs
    dsimp [s] at hp
    linarith
  · refine ⟨w v, Or.inr rfl, ?_⟩
    rw [fractionalCutCost_update]
    have hp : (w v - z v) * s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [(hz v).2]) (le_of_not_ge hs)
    dsimp [s] at hp
    linarith

/-- Finite coordinate rounding; this theorem assumes only the endpoint descent
property, which is proved for the actual graph cost above. -/
theorem finite_endpoint_rounding (F : (V → ℝ) → ℝ) (w z : V → ℝ)
    (hz : ∀ v, 0 ≤ z v ∧ z v ≤ w v)
    (hstep : ∀ g, (∀ v, 0 ≤ g v ∧ g v ≤ w v) → ∀ v,
      ∃ t, (t = 0 ∨ t = w v) ∧ F (Function.update g v t) ≤ F g) :
    ∃ g, (∀ v, 0 ≤ g v ∧ g v ≤ w v) ∧
      (∀ v, g v = 0 ∨ g v = w v) ∧ F g ≤ F z := by
  classical
  have hw (v : V) : 0 ≤ w v := le_trans (hz v).1 (hz v).2
  have hs (s : Finset V) : ∃ g, (∀ v, 0 ≤ g v ∧ g v ≤ w v) ∧
      (∀ v ∈ s, g v = 0 ∨ g v = w v) ∧ F g ≤ F z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨z, hz, by simp, le_rfl⟩
    | @insert v s hv ih =>
      obtain ⟨g, hg, hgs, hgz⟩ := ih
      obtain ⟨t, ht, hle⟩ := hstep g hg v
      refine ⟨Function.update g v t, ?_, ?_, le_trans hle hgz⟩
      · intro u
        by_cases hu : u = v
        · subst u
          simp only [Function.update_self]
          rcases ht with ht | ht
          · rw [ht]; exact ⟨le_rfl, hw v⟩
          · rw [ht]; exact ⟨hw v, le_rfl⟩
        · simpa [Function.update_of_ne hu] using hg u
      · intro u hu
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          simpa only [Function.update_self] using ht
        · have huv : u ≠ v := by
            intro huv
            subst u
            exact hv hu
          simpa only [Function.update_of_ne huv] using hgs u hu
  obtain ⟨g, hg, hgu, hle⟩ := hs Finset.univ
  exact ⟨g, hg, fun v => hgu v (Finset.mem_univ v), hle⟩

/-- All twin classes can be put on whole sides of the cut without raising its
cost. No triangle-free, normalization, rationality or positive-weight premise. -/
theorem fractionalCutCost_round_to_cut (G : SimpleGraph V) (w z : V → ℝ)
    (hz : ∀ v, 0 ≤ z v ∧ z v ≤ w v) :
    ∃ S : Set V, energy G (restricted w S) + energy G (restricted w Sᶜ) ≤
      fractionalCutCost G w z := by
  classical
  obtain ⟨g, _, hend, hle⟩ := finite_endpoint_rounding
    (fractionalCutCost G w) w z hz (fractionalCutCost_endpoint G w)
  let S : Set V := {v | g v = w v}
  have hg : restricted w S = g := by
    funext v
    rcases hend v with h | h
    · by_cases hw : w v = 0
      · simp [restricted, S, h, hw, eq_comm]
      · simp [restricted, S, h, hw, eq_comm]
    · simp [restricted, S, h]
  have hgc : restricted w Sᶜ = fun v => w v - g v := by
    funext v
    rcases hend v with h | h
    · by_cases hw : w v = 0
      · simp [restricted, S, h, hw, eq_comm]
      · simp [restricted, S, h, hw, eq_comm]
    · simp [restricted, S, h]
  refine ⟨S, ?_⟩
  rw [hg, hgc]
  exact hle

variable {U : Type*} [Fintype U]

/-- Independent twins, with all original adjacencies pulled back along `p`. -/
def twinGraph (G : SimpleGraph V) (p : U → V) : SimpleGraph U where
  Adj u v := G.Adj (p u) (p v)
  symm := by intro u v h; exact G.symm h
  loopless := by intro u; exact G.loopless (p u)

/-- Total mass of each twin class; empty classes are permitted. -/
def foldWeights (p : U → V) (a : U → ℝ) : V → ℝ :=
  fun v => ∑ u, if p u = v then a u else 0

theorem foldWeights_sum (p : U → V) (a : U → ℝ) (F : V → ℝ) :
    (∑ v, foldWeights p a v * F v) = ∑ u, a u * F (p u) := by
  classical
  simp only [foldWeights, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp

/-- The collapse preserves the unoriented energy exactly, including collisions
of vertices within a twin class (the original graph has no loops). -/
theorem energy_foldWeights (G : SimpleGraph V) (p : U → V) (a : U → ℝ) :
    energy G (foldWeights p a) = energy (twinGraph G p) a := by
  classical
  have hp : (∑ v, ∑ b, if G.Adj v b then
      foldWeights p a v * foldWeights p a b else 0) =
      ∑ u, ∑ b, if G.Adj (p u) (p b) then a u * a b else 0 := by
    calc
      _ = ∑ v, foldWeights p a v *
          ∑ b, foldWeights p a b * (if G.Adj v b then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> ring
      _ = ∑ u, a u *
          ∑ b, foldWeights p a b * (if G.Adj (p u) b then 1 else 0) :=
        foldWeights_sum p a _
      _ = ∑ u, a u * ∑ b, a b * (if G.Adj (p u) (p b) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [foldWeights_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> ring
  simp only [energy, twinGraph, hp]

omit [Fintype V] in
theorem foldWeights_restricted_bounds (p : U → V) (a : U → ℝ)
    (ha : ∀ u, 0 ≤ a u) (T : Set U) :
    ∀ v, 0 ≤ foldWeights p (restricted a T) v ∧
      foldWeights p (restricted a T) v ≤ foldWeights p a v := by
  classical
  intro v
  constructor
  · apply Finset.sum_nonneg
    intro u _
    by_cases hp : p u = v <;> by_cases hu : u ∈ T <;>
      simp [foldWeights, restricted, hp, hu, ha]
  · apply Finset.sum_le_sum
    intro u _
    by_cases hp : p u = v <;> by_cases hu : u ∈ T <;>
      simp [restricted, hp, hu, ha]

omit [Fintype V] in
theorem foldWeights_complement (p : U → V) (a : U → ℝ) (T : Set U) :
    foldWeights p (restricted a Tᶜ) =
      fun v => foldWeights p a v - foldWeights p (restricted a T) v := by
  classical
  funext v
  unfold foldWeights
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hp : p u = v <;> by_cases hu : u ∈ T <;>
    simp [restricted, hp, hu]

/-- Every actual cut of any finite independent-twin blow-up has a whole-class
cut of the original graph of no greater internal energy. -/
theorem twin_cut_rounds_to_original (G : SimpleGraph V) (p : U → V)
    (a : U → ℝ) (ha : ∀ u, 0 ≤ a u) (T : Set U) :
    ∃ S : Set V,
      energy G (restricted (foldWeights p a) S) +
        energy G (restricted (foldWeights p a) Sᶜ) ≤
      energy (twinGraph G p) (restricted a T) +
        energy (twinGraph G p) (restricted a Tᶜ) := by
  obtain ⟨S, hS⟩ := fractionalCutCost_round_to_cut G (foldWeights p a)
    (foldWeights p (restricted a T)) (foldWeights_restricted_bounds p a ha T)
  refine ⟨S, ?_⟩
  have hc := foldWeights_complement p a T
  unfold fractionalCutCost at hS
  rw [← hc, energy_foldWeights, energy_foldWeights] at hS
  exact hS

omit [Fintype V] [Fintype U] in
theorem twinGraph_triangleFree (G : SimpleGraph V) (p : U → V)
    (hG : TriangleFree G) : TriangleFree (twinGraph G p) := by
  intro a b c hab hbc hca
  exact hG (p a) (p b) (p c) hab hbc hca

/-- A bound for original weighted degrees also bounds oriented edge density. -/
theorem density_le_of_degree_bound (G : SimpleGraph V) (w : V → ℝ)
    (hw : Normalized w) (a : ℝ) (hD : ∀ v, weightedDegree G w v ≤ a) :
    2 * energy G w ≤ a := by
  rw [← weighted_degree_average]
  calc
    (∑ v, w v * weightedDegree G w v) ≤ ∑ v, w v * a := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (hD v) (hw.1 v)
    _ = a := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- In a triangle-free graph every neighborhood is independent. This is the
graphical bridge for restricting the BCL density range after completion. -/
theorem density_le_independent_bound (G : SimpleGraph V) (hG : TriangleFree G)
    (w : V → ℝ) (hw : Normalized w) (a : ℝ)
    (hA : ∀ S : Set V, IndependentSet G S → setMass w S ≤ a) :
    2 * energy G w ≤ a := by
  apply density_le_of_degree_bound G w hw a
  intro v
  rw [← neighbor_mass]
  exact hA (neighborSites G v) (neighborhood_independent G hG v)

#print axioms energy_update_coordinate
#print axioms fractionalCutCost_round_to_cut
#print axioms energy_foldWeights
#print axioms twin_cut_rounds_to_original
#print axioms density_le_independent_bound

end Erdos128
