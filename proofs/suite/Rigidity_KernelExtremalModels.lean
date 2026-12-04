import Rigidity_KernelDegreeFloor

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Classification on a space admitting exact submasses, once an independent
set of mass two fifths has been exhibited. The exterior degree floor is a conclusion
of the purchases and is not an assumption. -/
theorem extremal_models (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (carve : exactSubmass μ)
    (A : MeasSet X) (ia : stableSet μ W A.val) (mass : μ.real A.val=2/5)
    (alpha : kernelAlpha μ W=2/5) (beta : 1/50≤kernelBeta μ W) :
    balancedModel μ W Pentagon.adjacent ∨ balancedModel μ W Petersen.adjacent := by
  have maxA (S) (hS : stableSet μ W S) : μ.real S ≤ 2/5 := (independent_le_alpha μ hS).trans_eq alpha
  have floor := extremal_trace_floor μ hm hw sy ht carve A ia mass maxA beta
  rcases core_alternatives μ hm hw sy ht ia mass maxA beta floor with pent|⟨e,partners,weights⟩
  · exact Or.inl pent
  · exact Or.inr (three_petersen μ hm hw sy ht ia mass maxA beta floor e partners weights)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.extremal_models

