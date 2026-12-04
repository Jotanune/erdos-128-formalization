import Rigidity_KernelDefects
import Rigidity_SeparatedRows

open MeasureTheory Set Filter
open scoped symmDiff
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def edgeRow (W : X × X → ℝ) (x : X) := Prod.mk x ⁻¹' edges W

theorem binary_row_measure (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) {x : X} (hx : ∀ᵐ z ∂μ, W (x,z)=0 ∨ W (x,z)=1) :
    degree μ W x = μ.real (edgeRow W x) := by
  classical
  have eq : (fun z => W (x,z)) =ᵐ[μ] (edgeRow W x).indicator (fun _ => (1:ℝ)) := by
    filter_upwards [hx] with z h
    rcases h with hz|hz <;> simp [edgeRow,edges,Set.indicator,hz]
  rw [degree, integral_congr_ae eq,integral_indicator (show MeasurableSet (edgeRow W x) from measurable_prodMk_left (measurable_edges hm))]
  simp

theorem binary_common_measure (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) {x y : X} (hx : ∀ᵐ z ∂μ, W (x,z)=0 ∨ W (x,z)=1)
    (hy : ∀ᵐ z ∂μ, W (y,z)=0 ∨ W (y,z)=1) :
    commonDegree μ W (x,y) = μ.real (edgeRow W x ∩ edgeRow W y) := by
  classical
  have eq : (fun z => W (x,z)*W (y,z)) =ᵐ[μ]
      (edgeRow W x ∩ edgeRow W y).indicator (fun _ => (1:ℝ)) := by
    filter_upwards [hx,hy] with z u v
    rcases u with h|h <;> rcases v with k|k <;> simp [edgeRow,edges,Set.indicator,h,k]
  have mr (a : X) : MeasurableSet (edgeRow W a) := measurable_prodMk_left (measurable_edges hm)
  rw [commonDegree,integral_congr_ae eq,integral_indicator ((mr x).inter (mr y))]
  simp

theorem row_metric (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) {x y : X} (hx : ∀ᵐ z ∂μ, W (x,z)=0 ∨ W (x,z)=1)
    (hy : ∀ᵐ z ∂μ, W (y,z)=0 ∨ W (y,z)=1) :
    μ.real (edgeRow W x ∆ edgeRow W y) = degree μ W x + degree μ W y - 2*commonDegree μ W (x,y) := by
  have mr (a : X) : MeasurableSet (edgeRow W a) := measurable_prodMk_left (measurable_edges hm)
  rw [binary_row_measure μ hm hx,binary_row_measure μ hm hy,binary_common_measure μ hm hx hy,
    measureReal_symmDiff_eq (mr x) (mr y)]
  have l := measureReal_diff_add_inter (μ := μ) (s := edgeRow W x) (mr y)
  have r := measureReal_diff_add_inter (μ := μ) (s := edgeRow W y) (mr x)
  rw [inter_comm (edgeRow W y)] at r
  linarith

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.binary_row_measure
#print axioms SparseHalfSuite.Graphon.binary_common_measure
#print axioms SparseHalfSuite.Graphon.row_metric
