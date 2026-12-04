import Rigidity_CubeBills

open MeasureTheory Set Filter Finset R3Spectral
namespace SparseHalfSuite.Graphon
open CubePurchase
noncomputable section
variable {X : Type} [MeasurableSpace X]

def freeSet (i : Fin 8) : Finset Host :=
  {Sum.inl i} ∪ ((univ.filter (fun k : Fin 6 => ticket i k = 1)).map Function.Embedding.inr)

theorem free_cells : (∀ i : Fin 8, ∀ j ∈ freeSet i, ∀ k ∈ freeSet i, contact j k = false) ∧
    (∀ i : Fin 8, (univ.filter (fun k : Fin 6 => ticket i k = 1)).card = 3) := by decide

theorem free_mass (i : Fin 8) (a : Fin 8 → ℝ) :
    (∑ j ∈ freeSet i, room a j) = a i+3/10 := by
  let U := (univ.filter (fun k : Fin 6 => ticket i k = 1))
  have dis : Disjoint ({Sum.inl i} : Finset Host) (U.map Function.Embedding.inr) := by simp
  rw [freeSet,Finset.sum_union dis,Finset.sum_singleton,Finset.sum_map]
  change a i + (∑ _k ∈ U,(1/10:ℝ)) = _
  rw [sum_const,show U.card = 3 from free_cells.2 i];norm_num

theorem cube_constraints (μ : Measure X) [IsProbabilityMeasure μ]
    (c : X → Host) (hc : ∀ i, MeasurableSet (block c i)) (a : Fin 8 → ℝ)
    (masses : partMass μ c = room a) {W : X × X → ℝ} (hm : Measurable W) (hw : ∀ p, W p ∈ Set.Icc 0 1)
    (dom : W ≤ᵐ[μ.prod μ] fun p => link (c p.1) (c p.2))
    (alpha : ∀ S, stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50 ≤ kernelBeta μ W) :
    (∀ i, a i ≤ 1/10) ∧ (∀ i, Bills a i) := by
  letI : MeasurableSpace Host := ⊤
  have mc : Measurable c := measurable_to_countable' hc
  let U := fun p : X × X => link (c p.1) (c p.2)
  have non (p) : U p ∈ Set.Icc 0 1 := by dsimp [U,link];split_ifs <;> constructor <;> norm_num
  have above := beta_order μ hm (countable_model_measurable c hc link) hw non dom
  have eq := complete_kernel (W := U) μ c mc link Filter.EventuallyEq.rfl
  have cap := class_capacities μ c hc
  rw [masses] at eq cap
  refine ⟨?_,host_bills cap (beta.trans (above.trans_eq eq))⟩
  intro i
  have ind (j) (hj : j ∈ freeSet i) (k) (hk : k ∈ freeSet i) : link j k = 0 := by
    simp [link,free_cells.1 i j hj k hk]
  obtain ⟨S,independent,hS⟩ := lift_independent μ c hc (A := link) (W := U) EventuallyEq.rfl (freeSet i) ind
  have up := alpha _ (stable_of_upper μ (fun p => (hw p).1) dom independent)
  rw [hS,masses,free_mass] at up
  linarith

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.free_cells
#print axioms SparseHalfSuite.Graphon.free_mass
#print axioms SparseHalfSuite.Graphon.cube_constraints

