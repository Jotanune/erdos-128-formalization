import Rigidity_KernelRowMetric

open MeasureTheory Set Filter
open scoped symmDiff
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem twin_row_law (μ : Measure X) [IsProbabilityMeasure μ] [IsSeparable μ]
    {W : X × X → ℝ} (hm : Measurable W) {D c : ℝ} (c0 : 0<c) (cD : c<D)
    (reg : ∀ᵐ x ∂μ, degree μ W x=D)
    (pairs : ∀ᵐ p ∂(μ.prod μ),
      (W p=0 ∧ (commonDegree μ W p=c ∨ commonDegree μ W p=D)) ∨
      (W p=1 ∧ commonDegree μ W p=0)) :
    let r := sectionTrace μ (measurable_edges hm)
    (∀ᵐ x ∂μ, r x ∈ positiveRows μ r) ∧
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, r x = r y ↔ commonDegree μ W (x,y) = D := by
  let r := sectionTrace μ (measurable_edges hm)
  have bin := Measure.ae_ae_of_ae_prod (pairs.mono fun p h =>
    show W p=0 ∨ W p=1 from h.elim (fun v=>Or.inl v.1) (fun v=>Or.inr v.1))
  have law : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      μ.real (edgeRow W x ∆ edgeRow W y) = 2*(D-commonDegree μ W (x,y)) := by
    filter_upwards [bin,reg] with x hx dx
    filter_upwards [bin,reg] with y hy dy
    rw [row_metric μ hm hx hy,dx,dy];ring
  have twins : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, r x = r y ↔ commonDegree μ W (x,y) = D := by
    filter_upwards [law] with x hx
    filter_upwards [hx] with y d
    have equiv : r x = r y ↔ μ (edgeRow W x ∆ edgeRow W y) = 0 := by
      change Quotient.mk (traceRel μ) _ = Quotient.mk _ _ ↔ _
      rw [Quotient.eq];exact measure_symmDiff_eq_zero_iff.symm
    rw [equiv,← measureReal_eq_zero_iff]
    constructor <;> intro t <;> linarith
  refine ⟨separated_rows μ μ (measurable_edges hm) (gap := 2*(D-c)) (by linarith) ?_,twins⟩
  filter_upwards [law,twins,Measure.ae_ae_of_ae_prod pairs] with x lx tx px
  filter_upwards [lx,tx,px] with y d iffxy cases
  intro ne
  have neq : commonDegree μ W (x,y) ≠ D := fun h=>ne (iffxy.mpr h)
  change 2*(D-c) ≤ μ.real (edgeRow W x ∆ edgeRow W y)
  rw [d]
  rcases cases with ⟨_,h|h⟩|⟨_,h⟩
  · rw [h]
  · exact (neq h).elim
  · linarith

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.twin_row_law
