import Rigidity_KernelSupport

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
variable {X : Type} [MeasurableSpace X]

def noEdges (μ : Measure X) (W : X × X → ℝ) (s t : Set X) :=
  ∀ᵐ p ∂(μ.prod μ), p.1 ∈ s → p.2 ∈ t → ¬ 0 < W p

theorem noEdges_sections (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    noEdges μ W s t ↔ ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x ∈ s → y ∈ t → ¬ 0 < W (x,y) := by
  apply Measure.ae_prod_iff_ae_ae
  convert ((hs.prod ht).inter (measurable_edges hm)).compl using 1
  ext p
  simp only [mem_setOf_eq, mem_compl_iff,mem_inter_iff,mem_prod, edges]
  tauto

theorem noEdges_swap (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap) {s t : Set X} (no : noEdges μ W s t) :
    noEdges μ W t s := by
  have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae no
  filter_upwards [h,sy] with p hp eq
  intro t' s' edge
  exact hp s' t' (eq ▸ edge)

theorem independent_union (μ : Measure X) {W : X × X → ℝ} (non : ∀ p, 0 ≤ W p)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (ss : noEdges μ W s s) (st : noEdges μ W s t) (ts : noEdges μ W t s) (tt : noEdges μ W t t) :
    stableSet μ W (s ∪ t) := by
  refine ⟨hs.union ht,?_⟩
  filter_upwards [ss,st,ts,tt] with p a b c d
  intro x y
  have n : ¬ 0 < W p := by
    rcases x with x|x <;> rcases y with y|y <;> first | exact a x y | exact b x y | exact c x y | exact d x y
  exact le_antisymm (not_lt.mp n) (non p)

end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.noEdges_sections
#print axioms SparseHalfSuite.Graphon.noEdges_swap
#print axioms SparseHalfSuite.Graphon.independent_union

