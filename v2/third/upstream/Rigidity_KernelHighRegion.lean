import Rigidity_KernelCutBills
import Rigidity_KernelQuantile

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem restricted_edge_degrees (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (B : Set X) :
    ∀ᵐ p ∂(μ.prod μ), 0<W p → degree (μ.restrict B) W p.1 + degree (μ.restrict B) W p.2 ≤ μ.real B := by
  let ν := μ.restrict B
  have int (x : X) : Integrable (fun y => W (x,y)) ν :=
    bounded_integrable ν (hm.comp measurable_prodMk_left) (fun y => hw (x,y))
  filter_upwards [disjoint_neighbors μ hm hw ht] with p apart
  intro edge
  have sum : ∀ᵐ z ∂ν,W (p.1,z)+W (p.2,z) ≤ 1 := by
    filter_upwards [ae_restrict_of_ae (s := B) (apart edge)] with z hz
    by_cases h : 0<W (p.1,z)
    · have h' := not_lt.mp (fun h₂ => hz ⟨h,h₂⟩)
      linarith [(hw (p.1,z)).2]
    · linarith [not_lt.mp h,(hw (p.2,z)).2]
  have up := integral_mono_ae ((int p.1).add (int p.2)) (integrable_const (1:ℝ)) sum
  change (∫ z,W (p.1,z)+W (p.2,z) ∂ν) ≤ _ at up
  simpa [degree,integral_add (int p.1) (int p.2),ν,measureReal_restrict_apply_univ] using up

theorem upper_degree_stable (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (B : Set X) :
    stableSet μ W {x | μ.real B/2 < degree (μ.restrict B) W x} := by
  refine ⟨measurableSet_lt measurable_const (measurable_degree _ hm),?_⟩
  filter_upwards [restricted_edge_degrees μ hm hw ht B] with p edge
  intro x y
  have a : μ.real B/2 < degree _ W p.1 := x
  have b : μ.real B/2 < degree _ W p.2 := y
  by_contra n
  have high := edge (lt_of_le_of_ne (hw p).1 (Ne.symm n))
  linarith

/-- Selection of an exact submass. It holds, in particular, on the usual unit interval. -/
def exactSubmass (μ : Measure X) := ∀ (S : MeasSet X) (m : ℝ), m ∈ Icc 0 (μ.real S.val) →
  ∃ D : MeasSet X, D.val ⊆ S.val ∧ μ.real D.val = m

theorem middle_reserve (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5) (carve : exactSubmass μ)
    (B : MeasSet X) (b1 : μ.real B.val<1/2)
    (stop : ∀ᵐ y ∂(μ.restrict B.valᶜ), 1/10 ≤ degree (μ.restrict B.val) W y) :
    ∃ D : MeasSet X, Disjoint B.val D.val ∧ μ.real D.val=1-2/5-μ.real B.val ∧
      ∀ᵐ y ∂(μ.restrict D.val), degree (μ.restrict B.val) W y ∈ Icc (1/10) (μ.real B.val/2) := by
  let H := {x | μ.real B.val/2 < degree (μ.restrict B.val) W x}
  have ind := upper_degree_stable μ hm hw ht B.val
  have mh := alpha H ind
  let S : MeasSet X := ⟨(B.val ∪ H)ᶜ,(B.property.union ind.1).compl⟩
  have both := measureReal_union_le (μ := μ) B.val H
  have full := measureReal_add_measureReal_compl (μ := μ) (B.property.union ind.1)
  have size : 1-2/5-μ.real B.val ∈ Icc 0 (μ.real S.val) := by
    change 0 ≤ _ ∧ _ ≤ μ.real (B.val ∪ H)ᶜ
    simp only [measureReal_univ_eq_one] at full
    exact ⟨by linarith,by linarith⟩
  obtain ⟨D,sub,md⟩ := carve S _ size
  have out : D.val ⊆ B.valᶜ := fun x hx b => sub hx (Or.inl b)
  refine ⟨D,Set.disjoint_left.mpr (fun x b hx => out hx b),md,?_⟩
  filter_upwards [ae_restrict_mem D.property,stop.filter_mono (ae_mono (Measure.restrict_mono_set μ out))] with x hx low
  exact ⟨low,not_lt.mp (fun high => sub hx (Or.inr high))⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.restricted_edge_degrees
#print axioms SparseHalfSuite.Graphon.upper_degree_stable
#print axioms SparseHalfSuite.Graphon.middle_reserve

