import Rigidity_KernelExtendBuy
import Rigidity_KernelGreedyBudget

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Every cheap extension of the extremal independent set has exactly its
original mass. The maximal extension is constructed by nested unions. -/
theorem cheap_extension_mass (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (bin : ∀ p,W p=0 ∨ W p=1)
    (carve : exactSubmass μ) (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50≤kernelBeta μ W)
    (C : MeasSet X) (low : 2/5 ≤ μ.real C.val) (cheap : cheapRegion μ W C) : μ.real C.val=2/5 := by
  obtain ⟨B,cb,ok,maxi⟩ := maximal_extension μ (cheapRegion μ W) (cheap_limit μ hm hw) C cheap
  have stop := maximal_stops μ hm hw sy ht beta carve B ok maxi
  have small := cheap_below_half μ hm hw beta B ok
  have size := measureReal_mono (μ := μ) cb
  obtain ⟨D,sep,md,band⟩ := middle_reserve μ hm hw ht alpha carve B small (stop.mono fun _ h => h.le)
  have exactB := greedy_mass_rigid μ hm hw sy bin ht B D sep (low.trans size) small md ok.2 band beta
  exact le_antisymm (size.trans_eq exactB) low

theorem initial_floor (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (bin : ∀ p,W p=0 ∨ W p=1)
    (carve : exactSubmass μ) (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50≤kernelBeta μ W)
    (A : MeasSet X) (ind : stableSet μ W A.val) (mass : μ.real A.val=2/5) :
    ∀ᵐ y ∂(μ.restrict A.valᶜ), 1/10 < degree (μ.restrict A.val) W y := by
  have ok : cheapRegion μ W A := by
    unfold cheapRegion
    rw [mass,rectangle_independent μ ind];norm_num
  apply maximal_stops μ hm hw sy ht beta carve A ok
  intro T sub paid
  have high := measureReal_mono (μ := μ) sub
  rw [mass] at high ⊢
  exact (cheap_extension_mass μ hm hw sy ht bin carve alpha beta T high paid).le

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.cheap_extension_mass
#print axioms SparseHalfSuite.Graphon.initial_floor

