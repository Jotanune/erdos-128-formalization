import Rigidity_KernelThreePairs
import Rigidity_KernelModelAlpha

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X]

def balancedModel {n : ℕ} (μ : Measure X) (W : X × X → ℝ) (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ c : X → Fin n, Measurable c ∧ partMass μ c = Regular.uniform (Fin n) ∧
    W =ᵐ[μ.prod μ] fun p => realMatrix adj (c p.1) (c p.2)

theorem independent_le_alpha (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    {S : Set X} (ind : stableSet μ W S) : μ.real S ≤ kernelAlpha μ W := by
  apply le_csSup (s := μ.real '' {D | stableSet μ W D}) _ ⟨S,ind,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨D,_,rfl⟩
  simpa using measureReal_mono (μ := μ) (subset_univ D)

theorem classification_at_floor (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ind : stableSet μ W A) (mass : μ.real A = 2/5)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W)) :
    kernelAlpha μ W = 2/5 ∧ kernelBeta μ W = 1/50 ↔
      balancedModel μ W Pentagon.adjacent ∨ balancedModel μ W Petersen.adjacent := by
  constructor
  · intro equality
    have maxA (S) (hS : stableSet μ W S) : μ.real S ≤ 2/5 :=
      (independent_le_alpha μ hS).trans_eq equality.1
    rcases core_alternatives μ hm hw sy ht ind mass maxA equality.2.ge low with pent|⟨e,partners,weights⟩
    · exact Or.inl pent
    · exact Or.inr (three_petersen μ hm hw sy ht ind mass maxA equality.2.ge low e partners weights)
  · rintro (⟨c,hc,m,eq⟩|⟨c,hc,m,eq⟩)
    · exact pentagon_equality μ c hc m eq
    · exact petersen_equality μ c hc m eq

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.independent_le_alpha
#print axioms SparseHalfSuite.Graphon.classification_at_floor

