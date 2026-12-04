import Rigidity_KernelOnePair
import Rigidity_KernelCoreProfile

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem core_alternatives (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ind : stableSet μ W A) (mass : μ.real A = 2/5)
    (alpha : ∀ S, stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50 ≤ kernelBeta μ W)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W)) :
    let ν := μ.restrict Aᶜ
    let r := sectionTrace (μ.restrict A) (measurable_edges hm)
    let F := flipTrace (μ.restrict A)
    let P := pairedRows ν r F
    (∃ c : X → Fin 5, Measurable c ∧ partMass μ c = Regular.uniform (Fin 5) ∧
      W =ᵐ[μ.prod μ] fun z => realMatrix Pentagon.adjacent (c z.1) (c z.2)) ∨
    (∃ e : Fin 3 ⊕ Fin 3 ≃ P, (∀ i, (e (.inr i)).val = F (e (.inl i)).val) ∧
      ∀ j, fibreWeight ν r (e j).val = 1/10) := by
  classical
  let r := sectionTrace (μ.restrict A) (measurable_edges hm)
  let F := flipTrace (μ.restrict A)
  let P := pairedRows (μ.restrict Aᶜ) r F
  obtain ⟨S,e,pair,three|one⟩ := core_profile μ hm hw sy ht ind mass alpha beta low
  · obtain ⟨⟨k⟩,weights⟩ := three
    let φ := (Equiv.sumCongr k.symm k.symm).trans e
    right
    refine ⟨φ,fun i => pair (k.symm i),?_⟩
    rintro (j|j)
    · exact (weights (k.symm j)).1
    · exact (weights (k.symm j)).2
  · obtain ⟨⟨k⟩,weights⟩ := one
    let i := k.symm 0
    have unique (j : S) : j = i := k.injective (Subsingleton.elim _ _)
    let a := (e (.inl i)).val
    have all (t) (ht : t ∈ P) : t = a ∨ t = F a := by
      obtain ⟨v,hv⟩ := e.surjective (⟨t,ht⟩ : P)
      cases v with
      | inl j => exact Or.inl ((congrArg Subtype.val hv).symm.trans (congrArg (fun x => (e (.inl x)).val) (unique j)))
      | inr j => exact Or.inr ((congrArg Subtype.val hv).symm.trans ((congrArg (fun x => (e (.inr x)).val) (unique j)).trans (pair i)))
    left
    apply single_pentagon μ hm hw sy ht ind mass beta low a (paired_trace_mass μ hm A mass low (e (.inl i)).property) all
    exact ⟨(weights i).1, (congrArg (fibreWeight (μ.restrict Aᶜ) r) (pair i)).symm.trans (weights i).2⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.core_alternatives

