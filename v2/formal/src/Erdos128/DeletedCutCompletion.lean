import Erdos128.IndependentCompletion

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

/-- Delete exactly the original edges with both ends in X. Capacities are unchanged. -/
def deleteInside (G : SimpleGraph V) (X : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (u ∈ X ∧ v ∈ X)
  symm := by
    intro u v h
    exact ⟨G.symm h.1, fun hvu => h.2 ⟨hvu.2, hvu.1⟩⟩
  loopless := by
    intro v h
    exact G.loopless v h.1

omit [Fintype V] in
theorem deleteInside_triangleFree (G : SimpleGraph V) (hTF : TriangleFree G) (X : Set V) :
    TriangleFree (deleteInside G X) := by
  intro a b c hab hbc hca
  exact hTF a b c hab.1 hbc.1 hca.1

omit [Fintype V] in
theorem deleteInside_independent (G : SimpleGraph V) (X : Set V) :
    IndependentSet (deleteInside G X) X := by
  intro u v hu hv h
  exact h.2 ⟨hu, hv⟩

theorem energy_deleteInside_decomposition (G : SimpleGraph V) (X : Set V) (f : V → ℝ) :
    energy G f = energy (deleteInside G X) f + energy G (restricted f X) := by
  have hp (u v : V) : (if G.Adj u v then f u * f v else 0) =
      (if (deleteInside G X).Adj u v then f u * f v else 0) +
        (if G.Adj u v then restricted f X u * restricted f X v else 0) := by
    by_cases ha : G.Adj u v <;> by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;>
      simp [deleteInside, restricted, ha, hu, hv]
  have hs : (∑ u, ∑ v, if G.Adj u v then f u * f v else 0) =
      (∑ u, ∑ v, if (deleteInside G X).Adj u v then f u * f v else 0) +
        ∑ u, ∑ v, if G.Adj u v then restricted f X u * restricted f X v else 0 := by
    simp only [hp, Finset.sum_add_distrib]
  unfold energy
  rw [hs]
  ring

/-- Every original physical half pays at most the original internal X energy. -/
theorem restore_inside_energy_bound (G : SimpleGraph V) (X : Set V) {w f : V → ℝ}
    (hf : PhysicalHalf w f) :
    energy G f ≤ energy (deleteInside G X) f + energy G (restricted w X) := by
  rw [energy_deleteInside_decomposition]
  apply add_le_add_left
  apply energy_mono G
  · intro v
    by_cases hv : v ∈ X <;> simp [restricted, hv, (hf.1 v).1]
  · intro v
    by_cases hv : v ∈ X <;> simp [restricted, hv, (hf.1 v).2]

theorem deleted_cut_completion (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (X : Set V) (hx : (1 : ℝ) / 3 ≤ setMass w X) :
    ∃ f, PhysicalHalf w f ∧ energy G f ≤ energy G (restricted w X) + completionPsi (setMass w X) := by
  obtain ⟨f, hf, he⟩ := independent_completion (deleteInside G X) (deleteInside_triangleFree G hTF X)
    hw (setMass w X) hx X (deleteInside_independent G X) (le_refl _)
  have hr := restore_inside_energy_bound G X hf
  exact ⟨f, hf, by linarith⟩

theorem obstruction_completion_bound (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (T : ℝ) (hNo : NoCheapHalf G w T)
    (X : Set V) (hx : (1 : ℝ) / 3 ≤ setMass w X) :
    T ≤ energy G (restricted w X) + completionPsi (setMass w X) := by
  obtain ⟨f, hf, he⟩ := deleted_cut_completion G hTF hw X hx
  exact le_trans (hNo f hf) he

theorem strict_obstruction_completion_bound (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (T : ℝ)
    (hNo : ∀ f, PhysicalHalf w f → T < energy G f)
    (X : Set V) (hx : (1 : ℝ) / 3 ≤ setMass w X) :
    T < energy G (restricted w X) + completionPsi (setMass w X) := by
  obtain ⟨f, hf, he⟩ := deleted_cut_completion G hTF hw X hx
  exact lt_of_lt_of_le (hNo f hf) he

end Erdos128

#print axioms Erdos128.deleteInside_triangleFree
#print axioms Erdos128.energy_deleteInside_decomposition
#print axioms Erdos128.restore_inside_energy_bound
#print axioms Erdos128.deleted_cut_completion
#print axioms Erdos128.obstruction_completion_bound
#print axioms Erdos128.strict_obstruction_completion_bound
