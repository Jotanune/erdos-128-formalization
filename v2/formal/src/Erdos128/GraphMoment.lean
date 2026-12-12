import Erdos128.Definitions

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

def setMass (w : V → ℝ) (X : Set V) : ℝ := by
  classical
  exact ∑ u, if u ∈ X then w u else 0

def crossDegree (G : SimpleGraph V) (w : V → ℝ) (X : Set V) (v : V) : ℝ := by
  classical
  exact ∑ u, if u ∈ X ∧ G.Adj v u then w u else 0

def weightedDegree (G : SimpleGraph V) (nu : V → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ u, if G.Adj v u then nu u else 0

/-- No edge has both endpoints in this set. -/
def IndependentSet (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ a b, a ∈ U → b ∈ U → ¬ G.Adj a b

/-- The strict inequality is essential; no division by set mass is used. -/
def highCrossSet (G : SimpleGraph V) (w : V → ℝ) (X : Set V) : Set V :=
  {v | setMass w X < 2 * crossDegree G w X v}

theorem adjacent_crossDegree_sum_le (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) (X : Set V) {a b : V} (hab : G.Adj a b) :
    crossDegree G w X a + crossDegree G w X b ≤ setMass w X := by
  classical
  have hpoint (u : V) :
      (if u ∈ X ∧ G.Adj a u then w u else 0) +
      (if u ∈ X ∧ G.Adj b u then w u else 0) ≤
      (if u ∈ X then w u else 0) := by
    by_cases hX : u ∈ X
    · by_cases hau : G.Adj a u
      · have hbu : ¬ G.Adj b u := fun h => hTF a b u hab h (G.symm hau)
        simp [hX, hau, hbu]
      · by_cases hbu : G.Adj b u
        · simp [hX, hau, hbu]
        · simpa [hX, hau, hbu] using hw u
    · simp [hX]
  unfold crossDegree setMass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun u _ => hpoint u)

theorem highCrossSet_independent (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) (X : Set V) :
    IndependentSet G (highCrossSet G w X) := by
  intro a b ha hb hab
  change setMass w X < 2 * crossDegree G w X a at ha
  change setMass w X < 2 * crossDegree G w X b at hb
  have h := adjacent_crossDegree_sum_le G hTF w hw X hab
  linarith

/-- On any graph, degrees summed over an independent set count each incident
undirected edge once. The proof compares two ordered sums and uses symmetry;
there is no normalization or triangle-free assumption here. -/
theorem independent_degree_moment (G : SimpleGraph V) (nu : V → ℝ)
    (hnu : ∀ u, 0 ≤ nu u) (U : Set V) (hU : IndependentSet G U) :
    (∑ u, if u ∈ U then nu u * weightedDegree G nu u else 0) ≤ energy G nu := by
  classical
  have hleft :
      (∑ u, if u ∈ U then nu u * weightedDegree G nu u else 0) =
      ∑ u, ∑ v, if u ∈ U ∧ G.Adj u v then nu u * nu v else 0 := by
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ U
    · simp [hu, weightedDegree, Finset.mul_sum, mul_ite]
    · simp [hu]
  have hswap :
      (∑ u, ∑ v, if v ∈ U ∧ G.Adj u v then nu u * nu v else 0) =
      ∑ u, ∑ v, if u ∈ U ∧ G.Adj u v then nu u * nu v else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [G.adj_comm v u]
    split_ifs <;> ring
  have hbound :
      (∑ u, ∑ v, if u ∈ U ∧ G.Adj u v then nu u * nu v else 0) +
      (∑ u, ∑ v, if v ∈ U ∧ G.Adj u v then nu u * nu v else 0) ≤
      ∑ u, ∑ v, if G.Adj u v then nu u * nu v else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    by_cases huv : G.Adj u v
    · by_cases hu : u ∈ U
      · have hv : ¬ v ∈ U := fun h => hU u v hu h huv
        simp [hu, hv, huv]
      · by_cases hv : v ∈ U
        · simp [hu, hv, huv]
        · simpa [hu, hv, huv] using mul_nonneg (hnu u) (hnu v)
    · simp [huv]
  have htwice :
      (∑ u, if u ∈ U then nu u * weightedDegree G nu u else 0) +
      (∑ u, if u ∈ U then nu u * weightedDegree G nu u else 0) ≤
      ∑ u, ∑ v, if G.Adj u v then nu u * nu v else 0 := by
    simpa only [hswap, ← hleft] using hbound
  unfold energy
  linarith

/-- Graph-theoretic foundation of M2, with original capacities w defining the
high-price set and an arbitrary nonnegative law nu defining the moment. -/
theorem high_cross_degree_moment (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) (X : Set V)
    (nu : V → ℝ) (hnu : ∀ u, 0 ≤ nu u) :
    (∑ u, if u ∈ highCrossSet G w X then nu u * weightedDegree G nu u else 0) ≤
      energy G nu :=
  independent_degree_moment G nu hnu (highCrossSet G w X)
    (highCrossSet_independent G hTF w hw X)

/-- A normalized triangle-free two-vertex control shows why equality at the
threshold cannot be added to the high-price set. This refutes only that closed
threshold variant, not the sparse-half conjecture. -/
theorem closed_threshold_not_independent_on_edge :
    TriangleFree (⊤ : SimpleGraph Bool) ∧
    ¬ IndependentSet (⊤ : SimpleGraph Bool)
      {v | setMass (fun _ : Bool => (1 : ℝ) / 2) Set.univ ≤
        2 * crossDegree (⊤ : SimpleGraph Bool) (fun _ : Bool => (1 : ℝ) / 2) Set.univ v} := by
  classical
  constructor
  · intro a b c hab hbc hca
    cases a <;> cases b <;> cases c <;> simp_all
  · intro h
    have hf : false ∈
        {v | setMass (fun _ : Bool => (1 : ℝ) / 2) Set.univ ≤
          2 * crossDegree (⊤ : SimpleGraph Bool) (fun _ : Bool => (1 : ℝ) / 2) Set.univ v} := by
      norm_num [setMass, crossDegree, Fintype.univ_bool, SimpleGraph.top_adj]
    have ht : true ∈
        {v | setMass (fun _ : Bool => (1 : ℝ) / 2) Set.univ ≤
          2 * crossDegree (⊤ : SimpleGraph Bool) (fun _ : Bool => (1 : ℝ) / 2) Set.univ v} := by
      norm_num [setMass, crossDegree, Fintype.univ_bool, SimpleGraph.top_adj]
    exact h false true hf ht (by simp)

end Erdos128
