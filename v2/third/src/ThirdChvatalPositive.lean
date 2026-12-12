import ThirdCopies
import ThirdLimits

open MeasureTheory Set Filter R3Spectral Finset
namespace SparseHalfSuite.Graphon.Third
open ChvatalModel ChvatalModel.Supports FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem near_data : (∀ i,i∉near i) ∧ (∀ i,(near i).card = 4) := by decide

/-- A graphon with the minimum-degree floor and positive Chvátal
homomorphism support admits a half with this strictly subcritical cost.
Repeated vertices need not be excluded when the base law has atoms. -/
theorem chvatal_positive (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X × X → ℝ} (mw : Measurable W) (bw : ∀ p,W p ∈ Set.Icc 0 1)
    (ht : ∫ t,triangleTerm W t ∂((μ.prod μ).prod μ) = 0)
    (low : ∀ᵐ x ∂μ, 1/3 ≤ degree μ W x)
    (witness : 0 < iid μ 12 (copies W near)) :
    kernelBeta μ W ≤ 23/1152 := by
  obtain ⟨S,stable,size,apart,roots⟩ :=
    occurrence_cover (n:=11) μ mw bw ht low near near_data.1 witness
  refine chvatal_graphon μ mw bw low S stable size apart ?_
  have cap : ∀ᵐ x ∂μ, (trace S x).card ≤ 4 := by
    have one : ∀ᵐ x ∂μ,∀ i j,j∈near i → x∈S i → x∉S j := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      by_cases ji : j∈near i
      · exact (apart i j ji).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (ji h)
    filter_upwards [one] with x hx
    apply independent_card
    intro i hi
    apply Finset.disjoint_left.mpr
    intro j hj nj
    exact hx i j nj ((trace_iff ..).mp hi) ((trace_iff ..).mp hj)
  intro i
  have inc : {x | near i ⊆ trace S x} ≤ᶠ[ae μ] block (trace S) (near i) := by
    filter_upwards [cap] with x hx
    intro hold
    exact (Finset.eq_of_subset_of_card_le hold ((near_data.2 i).symm ▸ hx)).symm
  exact ENNReal.toReal_pos (roots i |>.trans_le (measure_mono_ae inc) |>.ne') (measure_ne_top μ _)

/-- Support of a Chvátal copy also excludes a nonzero mean-deficit
obstruction. This assertion only narrows the possible limit. -/
theorem reduced_obstruction (compactness : KernelCutCompactness)
    (sample : FiniteCutApproximation)
    (pentagon : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Pentagon.adjacent) η)
    (sequence : ∀ η : ℝ,0<η → ∃ U,AdmissibleKernel U ∧ deficit levelMeasure U ≤ η ∧
      1/50 < kernelBeta levelMeasure U) :
    ∃ W,AdmissibleKernel W ∧ (∀ᵐ x ∂levelMeasure, 1/3 ≤ degree levelMeasure W x) ∧
      kernelAlpha levelMeasure W < 2/5 ∧ 1/50 ≤ kernelBeta levelMeasure W ∧
      iid levelMeasure 12 (copies W near) = 0 := by
  obtain ⟨W,hw,low,small,bad⟩ := deficit_obstruction compactness sample pentagon sequence
  refine ⟨W,hw,low,small,bad,?_⟩
  by_contra miss
  have bill := chvatal_positive levelMeasure hw.meas hw.range hw.triangle low
    (pos_iff_ne_zero.mpr miss)
  linarith
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.near_data
#print axioms SparseHalfSuite.Graphon.Third.chvatal_positive
#print axioms SparseHalfSuite.Graphon.Third.reduced_obstruction
