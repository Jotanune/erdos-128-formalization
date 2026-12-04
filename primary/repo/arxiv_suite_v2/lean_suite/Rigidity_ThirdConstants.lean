import Rigidity_ThirdSampling
open MeasureTheory
namespace SparseHalfSuite.Graphon
/-- The window printed in the paper. Its positive radius is existential. -/
theorem third_stability_constants (classification : RegulatedFourTargets) (catalogue : TwelveCensus)
    (targets : TargetClassification) (sample : FiniteCutApproximation)
    (compactness : KernelCutCompactness) (counting : StarBookCounting) :
    (1151/57600:ℝ)<1/50 ∧ ∃ η : ℝ,0<η ∧ ∀ U : ℝ×ℝ→ℝ, AdmissibleKernel U →
      (∀ᵐ x ∂levelMeasure,1/3-η≤degree levelMeasure U x) → kernelAlpha levelMeasure U≤1/3+η →
      kernelBeta levelMeasure U<1151/57600 := by
  refine ⟨by norm_num,unrestricted_third_window classification catalogue targets sample compactness counting ?_⟩
  norm_num
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.third_stability_constants
