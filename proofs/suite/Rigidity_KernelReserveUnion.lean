import Rigidity_KernelFibreDegree
import Rigidity_KernelReserveMass

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Countable J]

theorem balanced_union (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) {A : Set X} (C : J → MeasSet X)
    (dis : Pairwise fun i j => Disjoint (C i).val (C j).val) {z : J → ℝ} {t : ℝ} (quota : HasSum z (t/2))
    (mass : ∀ j,μ.real (C j).val=2*z j)
    (constant : ∀ j,∀ᵐ x ∂(μ.restrict A),degree (μ.restrict (C j).val) W x=z j) :
    let U := ⋃ i,(C i).val
    μ.real U=t ∧ ∀ᵐ x ∂(μ.restrict A),degree (μ.restrict U) W x=t/2 := by
  let U := ⋃ i,(C i).val
  have b := hasSum_integral_iUnion (fun i => (C i).property) dis (integrable_const (μ := μ) (1:ℝ)).integrableOn
  have sum : HasSum (fun j => 2*z j) (μ.real U) := by simpa [U,setIntegral_const,mass] using b
  refine ⟨sum.unique (by convert quota.mul_left 2 using 1;ring),?_⟩
  filter_upwards [ae_all_iff.mpr constant] with x hx
  have int : Integrable (fun y => W (x,y)) μ := bounded_integrable μ (hm.comp measurable_prodMk_left) (fun y => hw (x,y))
  have hs := hasSum_integral_iUnion (fun i => (C i).property) dis int.integrableOn
  change HasSum (fun i => degree (μ.restrict (C i).val) W x) (degree (μ.restrict U) W x) at hs
  simpa only [hx] using hs.unique (by simpa only [hx] using quota)

theorem slice_pair (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (bin : ∀ p,W p=0 ∨ W p=1) {A : Set X} (ha : MeasurableSet A) (s : MeasSet X)
    (B C : MeasSet X) (sep : Disjoint B.val C.val)
    (src : B.val ⊆ outsideFibre μ hm A s) (dst : C.val ⊆ outsideFibre μ hm A (traceComplement ha s))
    {z : ℝ} (b : μ.real B.val=z) (c : μ.real C.val=z) :
    μ.real (B.val ∪ C.val)=2*z ∧
      ∀ᵐ x ∂(μ.restrict A),degree (μ.restrict (B.val ∪ C.val)) W x=z := by
  refine ⟨by rw [measureReal_union sep C.property,b,c];ring,?_⟩
  filter_upwards [matched_degree μ hm sy bin ha s B C src dst (b.trans c.symm)] with x hx
  have int : Integrable (fun y => W (x,y)) μ := bounded_integrable μ (hm.comp measurable_prodMk_left) (fun y => hw (x,y))
  unfold degree
  rw [setIntegral_union sep C.property int.integrableOn int.integrableOn]
  exact hx.trans b

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.balanced_union
#print axioms SparseHalfSuite.Graphon.slice_pair

