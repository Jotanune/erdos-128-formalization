import Rigidity_KernelPairBounds
import Rigidity_KernelMatchingProfile

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem summable_part_mass {I : Type} [Countable I] (μ : Measure X) [IsFiniteMeasure μ]
    (c : X → I) (hc : ∀ i, MeasurableSet (block c i)) : Summable (partMass μ c) := by
  have series := block_series μ c hc (integrable_const (μ := μ) (1:ℝ))
  have o : occupation μ c (fun _ => (1:ℝ)) = partMass μ c := by ext i; simp [occupation,partMass,setIntegral_const]
  rw [o] at series
  exact series.summable

set_option maxHeartbeats 550000 in
/-- Starting with the degree floor into a largest independent set, the exterior row
distribution itself has exactly one complementary pair or exactly three. -/
theorem core_profile (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ind : stableSet μ W A) (mass : μ.real A = 2/5)
    (alpha : ∀ S, stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50 ≤ kernelBeta μ W)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W)) :
    let ν := μ.restrict Aᶜ
    let r := sectionTrace (μ.restrict A) (measurable_edges hm)
    let F := flipTrace (μ.restrict A)
    let P := pairedRows ν r F
    let w := fibreWeight ν r
    ∃ (S : Set P) (e : S ⊕ S ≃ P), (∀ j : S, (e (.inr j)).val = F (e (.inl j)).val) ∧
      ((Nonempty (S ≃ Fin 3) ∧ ∀ i, w (e (.inl i)).val=1/10 ∧ w (e (.inr i)).val=1/10) ∨
       (Nonempty (S ≃ Fin 1) ∧ ∀ i, w (e (.inl i)).val=1/5 ∧ w (e (.inr i)).val=1/5)) := by
  classical
  let ν := μ.restrict Aᶜ
  let r := sectionTrace (μ.restrict A) (measurable_edges hm)
  let F := flipTrace (μ.restrict A)
  let P := pairedRows ν r F
  let w := fibreWeight ν r
  have maximum : ∀ S, stableSet μ W S → μ.real S ≤ μ.real A := by simpa [mass] using alpha
  obtain ⟨S,e,count,pairs,order,dom⟩ := paired_model μ hm hw sy ht A ind mass maximum low
  letI : Countable S := count
  letI : DecidableEq S := Classical.decEq S
  have pair (j : S) : (e (.inr j)).val = F (e (.inl j)).val := pairs j
  let c := partitionLabel A r P e
  let u := fun j : S => w (e (.inl j)).val
  let v := fun j : S => w (e (.inr j)).val
  have hr := measurable_fibre (μ.restrict A) (measurable_edges hm)
  have hc := measurable_partition A ind.1 r hr P (measurable_paired_region ν hr F).2 e
  have m := partition_weights μ A r hr P e
  rw [mass] at m
  have series := summable_part_mass μ c hc
  change Summable (partMass μ (partitionLabel A r P e)) at series
  rw [m] at series
  have us : Summable u := series.comp_injective (show Function.Injective (@smallLabel S) from fun _ _ h => Sum.inr.inj (Sum.inl.inj h))
  have vs : Summable v := series.comp_injective (show Function.Injective (@largeLabel S) from fun _ _ h => Sum.inr.inj h)
  refine ⟨S,e,pairs,matching_profile μ c hc _ u v m us vs (fun i => (order i).1)
    (fun i => (order i).2.1) (fun i => (order i).2.2) ?_ hm hw dom alpha beta⟩
  intro i j ij
  have n : (e (.inl i)).val ≠ (e (.inl j)).val := fun h => ij (Sum.inl.inj (e.injective (Subtype.ext h)))
  have o : (e (.inl j)).val ≠ F (e (.inl i)).val := by
    rw [← pair i]
    exact fun h => Sum.noConfusion (e.injective (Subtype.ext h))
  have b := exterior_pair_bound μ hm hw sy ht ind mass alpha beta low (e (.inl i)).val (e (.inl j)).val
    (paired_trace_mass μ hm A mass low (e (.inl i)).property)
    (paired_trace_mass μ hm A mass low (e (.inl j)).property) n o
  change (w _ + w (F _)) + (w _ + w (F _)) ≤ _ at b
  rw [← pair i,← pair j] at b
  exact b

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.summable_part_mass
#print axioms SparseHalfSuite.Graphon.core_profile

