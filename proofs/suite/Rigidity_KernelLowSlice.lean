import Rigidity_KernelReserveTransfer

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem make_low_slice (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (bin : ∀ p,W p=0 ∨ W p=1) (carve : exactSubmass μ)
    (A : MeasSet X) (ia : stableSet μ W A.val) (mass : μ.real A.val=2/5)
    (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50≤kernelBeta μ W)
    (pos : 0<μ.real (lowRegion μ W A.val)) :
    let L := lowRegion μ W A.val
    let C := cheapShore μ W A.val
    ∃ D : MeasSet X,D.val ⊆ C ∧ μ.real D.val=1/5 ∧ 0<μ.real (D.val ∩ L) ∧
      ∀ᵐ x ∂(μ.restrict A.val),degree (μ.restrict D.val) W x≤1/10 := by
  let L := lowRegion μ W A.val
  let C := cheapShore μ W A.val
  let g := degree (μ.restrict A.val) W
  let dL := degree (μ.restrict L) W
  have lm : MeasurableSet L := A.property.compl.inter (measurableSet_lt (measurable_degree _ hm) measurable_const)
  have incl : L ⊆ C := fun y h => ⟨h.1,(show g y<1/5 from h.2).le⟩
  have test := ae_restrict_of_ae (s := A.val) (low_neighbour_test μ hm hw sy ht bin A ia mass beta)
  by_cases small : μ.real L<1/5
  · obtain ⟨V,va,sep,sz,regular,flat⟩ := make_reserve μ hm hw sy ht bin carve A ia mass alpha small
    let D : MeasSet X := ⟨L ∪ V.val,lm.union V.property⟩
    have vc : V.val ⊆ C := fun y v => ⟨va v,(regular y v).le⟩
    have dc : D.val ⊆ C := union_subset incl vc
    have md : μ.real D.val=1/5 := by
      change μ.real (L ∪ V.val)=_
      rw [measureReal_union sep V.property,sz];ring
    have dl : D.val ∩ L=L := inter_eq_right.mpr subset_union_left
    refine ⟨D,dc,md,dl ▸ pos,?_⟩
    filter_upwards [test,flat] with x row eq
    by_cases plus : 0<dL x
    · exact (degree_subset μ hm hw dc x).trans (row plus).le
    · have zero : dL x=0 := le_antisymm (not_lt.mp plus) (degree_range (μ.restrict L) hm hw x).1
      change degree (μ.restrict (L ∪ V.val)) W x≤1/10
      rw [degree_union μ hm hw sep V.property,show degree (μ.restrict L) W x=0 from zero,eq]
      change 0+(1/5-μ.real L)/2≤1/10
      change 0<μ.real L at pos
      linarith
  · obtain ⟨D,sub,sz⟩ := carve (⟨L,lm⟩ : MeasSet X) (1/5) ⟨by norm_num,not_lt.mp small⟩
    have dc := sub.trans incl
    refine ⟨D,dc,sz,?_,?_⟩
    · rw [inter_eq_left.mpr sub,sz];norm_num
    · filter_upwards [test] with x row
      by_cases plus : 0<dL x
      · exact (degree_subset μ hm hw dc x).trans (row plus).le
      · exact (degree_subset μ hm hw sub x).trans ((not_lt.mp plus).trans (by norm_num))

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.make_low_slice

