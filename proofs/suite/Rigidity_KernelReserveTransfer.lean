import Rigidity_KernelBalancedReserve

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem make_reserve (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (bin : ∀ p,W p=0 ∨ W p=1) (carve : exactSubmass μ)
    (A : MeasSet X) (ia : stableSet μ W A.val) (mass : μ.real A.val=2/5)
    (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5) (sm : μ.real (lowRegion μ W A.val)<1/5) :
    let L := lowRegion μ W A.val
    let t := 1/5-μ.real L
    ∃ V : MeasSet X, V.val ⊆ A.valᶜ ∧ Disjoint L V.val ∧ μ.real V.val=t ∧
      (∀ y ∈ V.val,degree (μ.restrict A.val) W y=1/5) ∧
      ∀ᵐ x ∂(μ.restrict A.val),degree (μ.restrict V.val) W x=t/2 := by
  let L := lowRegion μ W A.val
  let H := Lᶜ
  let ν := μ.restrict H
  let t := 1/5-μ.real L
  have lm : MeasurableSet L := A.property.compl.inter (measurableSet_lt (measurable_degree _ hm) measurable_const)
  obtain ⟨stable,ma,sym,triangle,bound⟩ := trimmed_independent μ hm hw sy ht A ia mass alpha
  obtain ⟨same,floor⟩ := trimmed_floor μ hm bin A
  have fits : t ≤ ν.real univ-4/5 := by
    have parts := measureReal_add_measureReal_compl (μ := μ) lm
    simp only [measureReal_univ_eq_one] at parts
    dsimp [ν,H,t];rw [measureReal_restrict_apply_univ];linarith
  obtain ⟨U,ua,mU,regular,flat⟩ := balanced_reserve ν hm hw sym triangle bin (restrict_submass μ carve lm.compl)
    A stable ma bound floor (show 0<t from sub_pos.mpr sm) fits
  let V : MeasSet X := ⟨U.val ∩ H,U.property.inter lm.compl⟩
  have cut : ν.restrict U.val=μ.restrict V.val := Measure.restrict_restrict U.property
  have p : Disjoint L V.val := disjoint_left.mpr fun _ l v => v.2 l
  refine ⟨V,inter_subset_left.trans ua,p,(measureReal_restrict_apply U.property).symm.trans mU,?_,?_⟩
  · intro y v
    rw [←same];exact regular y v.1
  · rw [←same,←cut];exact flat

theorem degree_subset (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ} (hm : Measurable W)
    (hw : ∀ p,W p ∈ Icc 0 1) {s t : Set X} (sub : s⊆t) (x : X) :
    degree (μ.restrict s) W x≤degree (μ.restrict t) W x := by
  apply integral_mono_measure (Measure.restrict_mono_set μ sub) (Eventually.of_forall fun y => (hw (x,y)).1)
    (bounded_integrable (μ.restrict t) (hm.comp measurable_prodMk_left) (fun y => hw (x,y)))

theorem degree_union (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ} (hm : Measurable W)
    (hw : ∀ p,W p ∈ Icc 0 1) {s t : Set X} (sep : Disjoint s t) (mt : MeasurableSet t) (x : X) :
    degree (μ.restrict (s ∪ t)) W x=degree (μ.restrict s) W x+degree (μ.restrict t) W x := by
  have int : Integrable (fun y => W (x,y)) μ := bounded_integrable μ (hm.comp measurable_prodMk_left) (fun y => hw (x,y))
  exact setIntegral_union sep mt int.integrableOn int.integrableOn

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.make_reserve
#print axioms SparseHalfSuite.Graphon.degree_subset
#print axioms SparseHalfSuite.Graphon.degree_union

