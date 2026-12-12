import Rigidity_KernelAttainment
import Rigidity_KernelExtremalModels

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Equality classification for symmetric triangle-free kernels on a probability
space with exact submasses. No independent set or degree floor is an input. -/
theorem graphon_equality (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (carve : exactSubmass μ) :
    kernelAlpha μ W = 2/5 ∧ kernelBeta μ W = 1/50 ↔
      balancedModel μ W Pentagon.adjacent ∨ balancedModel μ W Petersen.adjacent := by
  constructor
  · rintro ⟨alpha,beta⟩
    obtain ⟨A,ind,mass⟩ := independence_attained μ hm
    exact extremal_models μ hm hw sy ht carve A ind (mass.trans alpha) alpha beta.ge
  · rintro (⟨c,hc,m,eq⟩|⟨c,hc,m,eq⟩)
    · exact pentagon_equality μ c hc m eq
    · exact petersen_equality μ c hc m eq

/-- The probability space of the graphon theorem is Lebesgue measure on the
unit interval. Its exact-submass property is a theorem. -/
theorem unit_interval_equality {W : ℝ × ℝ → ℝ} (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1)
    (sy : ∀ᵐ p ∂(levelMeasure.prod levelMeasure), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((levelMeasure.prod levelMeasure).prod levelMeasure)=0) :
    kernelAlpha levelMeasure W = 2/5 ∧ kernelBeta levelMeasure W = 1/50 ↔
      balancedModel levelMeasure W Pentagon.adjacent ∨ balancedModel levelMeasure W Petersen.adjacent :=
  graphon_equality levelMeasure hm hw sy ht unit_interval_submass

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.graphon_equality
#print axioms SparseHalfSuite.Graphon.unit_interval_equality

