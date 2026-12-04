import Rigidity_TriangleKernel
import Rigidity_MeasurablePairs
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
variable {X : Type*} [MeasurableSpace X]

theorem half_trace_complement (ν : Measure X) [IsFiniteMeasure ν] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) {h : ℝ} (total : ν.real univ = 2*h)
    (slo : h ≤ ν.real s) (tlo : h ≤ ν.real t)
    (apart : ∀ᵐ z ∂ν, ¬ (z ∈ s ∧ z ∈ t)) :
    t =ᵐ[ν] sᶜ ∧ ν.real s = h ∧ ν.real t = h := by
  have incl : t ≤ᵐ[ν] sᶜ := apart.mono fun _ dis ht' hs' => dis ⟨hs',ht'⟩
  have smaller : ν.real t ≤ ν.real sᶜ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae incl)
  have both := measureReal_add_measureReal_compl (μ := ν) hs
  have rev : ν.real sᶜ ≤ ν.real t := by linarith
  have eq := ae_eq_of_ae_subset_of_measure_ge incl
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp rev)
    ht.nullMeasurableSet (measure_ne_top _ _)
  exact ⟨eq, by linarith, by linarith⟩

def edges (W : X × X → ℝ) : Set (X × X) := {p | 0 < W p}

theorem measurable_edges {W : X × X → ℝ} (hm : Measurable W) : MeasurableSet (edges W) :=
  measurableSet_lt measurable_const hm

/-- On the exterior the part of degree above one fifth has no exterior neighbors.
The remaining edges join complementary classes of measurable traces. -/
theorem exterior_edges (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    (A : Set X) (mass : μ.real A = 2/5)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W)) :
    ∀ᵐ x ∂(μ.restrict Aᶜ), ∀ᵐ y ∂(μ.restrict Aᶜ), 0 < W (x,y) →
      sectionTrace (μ.restrict A) (measurable_edges hm) y =
        flipTrace _ (sectionTrace (μ.restrict A) (measurable_edges hm) x) ∧
      (μ.restrict A).real (Prod.mk x ⁻¹' edges W) = 1/5 ∧
      (μ.restrict A).real (Prod.mk y ⁻¹' edges W) = 1/5 := by
  have dis := Measure.ae_ae_of_ae_prod (disjoint_neighbors μ hm hw ht)
  have total : (μ.restrict A).real univ = 2*(1/5 : ℝ) := by
    norm_num [mass]
  filter_upwards [ae_restrict_of_ae dis, low] with x hx lx
  filter_upwards [ae_restrict_of_ae hx, low] with y hy ly
  intro e
  have r := half_trace_complement (μ.restrict A) (measurable_prodMk_left (measurable_edges hm))
    (measurable_prodMk_left (measurable_edges hm)) total lx ly (ae_restrict_of_ae (hy e))
  exact ⟨Quotient.sound r.1, r.2⟩

/-- Countable paired classes contain every exterior edge up to a product-null set;
in particular the unpaired remainder is independent and anticomplete to those classes. -/
theorem paired_kernel (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    (A : Set X) (mass : μ.real A = 2/5)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W)) :
    let ν := μ.restrict Aᶜ
    let r := sectionTrace (μ.restrict A) (measurable_edges hm)
    let P := pairedRows ν r (flipTrace _)
    P.Countable ∧ MeasurableSet (r ⁻¹' P) ∧
      (∀ᵐ x ∂ν, r x ∉ P → ∀ᵐ y ∂ν, ¬ 0 < W (x,y)) := by
  dsimp only
  have mf := measurable_fibre (μ.restrict A) (measurable_edges hm)
  have region := measurable_paired_region (μ.restrict Aᶜ) mf (flipTrace (μ.restrict A))
  refine ⟨region.1, region.2, isolated_remainder (μ.restrict Aᶜ) mf (flip_involution _) ?_⟩
  filter_upwards [exterior_edges μ hm hw ht A mass low] with x hx
  filter_upwards [hx] with y hy
  exact fun e => (hy e).1

end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.half_trace_complement
#print axioms SparseHalfSuite.Graphon.measurable_edges
#print axioms SparseHalfSuite.Graphon.exterior_edges
#print axioms SparseHalfSuite.Graphon.paired_kernel

