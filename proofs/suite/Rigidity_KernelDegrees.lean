import Rigidity_KernelSupport

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def degree (μ : Measure X) (W : X × X → ℝ) (x : X) := ∫ y, W (x,y) ∂μ

theorem bounded_integrable {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {f : Y → ℝ} (mf : Measurable f) {b : ℝ} (bound : ∀ x, f x ∈ Icc 0 b) : Integrable f ν :=
  (integrable_const b).mono' mf.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (bound x).1]; exact (bound x).2)

theorem measurable_degree (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ} (hm : Measurable W) :
    Measurable (degree μ W) := hm.stronglyMeasurable.integral_prod_right'.measurable

theorem degree_range (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (x : X) :
    degree μ W x ∈ Icc 0 (μ.real univ) := by
  have int : Integrable (fun y => W (x,y)) μ := bounded_integrable μ (hm.comp measurable_prodMk_left) (fun y => hw (x,y))
  refine ⟨integral_nonneg (fun _ => (hw _).1),?_⟩
  have up := integral_mono int (integrable_const (1:ℝ)) (fun y => (hw (x,y)).2)
  simpa [degree,integral_const] using up

theorem edge_degree_sum (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0) :
    ∀ᵐ p ∂(μ.prod μ), 0 < W p → degree μ W p.1 + degree μ W p.2 ≤ μ.real univ := by
  have int (x : X) : Integrable (fun y => W (x,y)) μ := bounded_integrable μ (hm.comp measurable_prodMk_left) (fun y => hw (x,y))
  filter_upwards [disjoint_neighbors μ hm hw ht] with p apart
  intro edge
  have terms : ∀ᵐ z ∂μ, W (p.1,z)+W (p.2,z) ≤ 1 := by
    filter_upwards [apart edge] with z dis
    rcases le_or_gt (W (p.1,z)) 0 with l|r
    · linarith [(hw (p.2,z)).2]
    · have a : W (p.2,z) ≤ 0 := not_lt.mp (fun h => dis ⟨r,h⟩)
      linarith [(hw (p.1,z)).2]
  have up := integral_mono_ae ((int p.1).add (int p.2)) (integrable_const (1:ℝ)) terms
  change (∫ z, W (p.1,z)+W (p.2,z) ∂μ) ≤ _ at up
  simpa [degree,integral_add (int p.1) (int p.2),integral_const] using up

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.bounded_integrable
#print axioms SparseHalfSuite.Graphon.measurable_degree
#print axioms SparseHalfSuite.Graphon.degree_range
#print axioms SparseHalfSuite.Graphon.edge_degree_sum

