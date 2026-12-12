import Rigidity_KernelMomentLimits
import Rigidity_KernelCutBills

open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon.Third
noncomputable section
variable {X : Type} [MeasurableSpace X]

def gap (μ : Measure X) (W : X × X → ℝ) (x : X) :=
  max (1 / 3 - degree μ W x) 0

def deficit (μ : Measure X) (W : X × X → ℝ) := ∫ x, gap μ W x ∂μ

theorem gap_int (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) : Integrable (gap μ W) μ := by
  apply bounded_integrable μ ((measurable_const.sub (measurable_degree μ hm)).max measurable_const)
    (b := 1/3)
  intro x
  exact ⟨le_max_right ..,max_le (sub_le_self _ (degree_range μ hm hw x).1) (by norm_num)⟩

theorem deficit_zero (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) :
    deficit μ W = 0 ↔ ∀ᵐ x ∂μ, 1/3 ≤ degree μ W x := by
  unfold deficit
  have hn : ∀ x, 0 ≤ gap μ W x := fun _ => le_max_right ..
  rw [integral_eq_zero_iff_of_nonneg hn (gap_int μ hm hw)]
  constructor
  · intro h
    filter_upwards [h] with x hx
    exact sub_nonpos.mp (le_trans (le_max_left _ _) hx.le)
  · intro h
    filter_upwards [h] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)

/-- Testing the rectangle against the below-threshold set gives the
sharp factor one. No regularity or restriction on the other degrees. -/
theorem deficit_compare (μ : Measure X) [IsFiniteMeasure μ] {W U : X × X → ℝ}
    (mw : Measurable W) (bw : ∀ p, W p ∈ Icc 0 1)
    (mu : Measurable U) (bu : ∀ p, U p ∈ Icc 0 1)
    {δ : ℝ} (cut : rectBound μ (fun p => W p - U p) δ) :
    deficit μ W ≤ deficit μ U + δ := by
  let S := {x | degree μ W x < 1 / 3}
  have meas : MeasurableSet S := measurableSet_lt (measurable_degree μ mw) measurable_const
  have intW : Integrable (degree μ W) μ := bounded_integrable μ (measurable_degree μ mw)
    (degree_range μ mw bw)
  have intU : Integrable (degree μ U) μ := bounded_integrable μ (measurable_degree μ mu)
    (degree_range μ mu bu)
  let a := (∫ x in S, degree μ W x ∂μ)
  let b := (∫ x in S, degree μ U x ∂μ)
  have test : |a - b| ≤ δ := by
    have old := cut S univ meas MeasurableSet.univ
    rw [integral_sub (bounded_integrable _ mw bw) (bounded_integrable _ mu bu)] at old
    change |rectangleBill μ W S univ - rectangleBill μ U S univ| ≤ δ at old
    rwa [rectangle_rows μ mw bw, rectangle_rows μ mu bu, Measure.restrict_univ] at old
  have bound : deficit μ W ≤ deficit μ U + (b-a) := by
    have int : Integrable (fun x => degree μ U x - degree μ W x) μ := intU.sub intW
    have point x : gap μ W x ≤ gap μ U x + S.indicator
        (fun y => degree μ U y - degree μ W y) x := by
      by_cases h : x ∈ S
      · rw [indicator_of_mem h]
        change degree μ W x < 1/3 at h
        unfold gap
        rw [max_eq_left (sub_nonneg.mpr h.le)]
        linarith only [le_max_left (1/3-degree μ U x) (0:ℝ)]
      · rw [indicator_of_notMem h,add_zero]
        change ¬degree μ W x < 1/3 at h
        unfold gap
        rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
        exact le_max_right .. 
    have up := integral_mono (gap_int μ mw bw) ((gap_int μ mu bu).add (int.indicator meas)) point
    simp only [Pi.add_apply] at up
    rw [integral_add (gap_int μ mu bu) (int.indicator meas),integral_indicator meas,
      integral_sub intU.integrableOn intW.integrableOn] at up
    exact up
  linarith only [bound,(abs_le.mp test).1]

theorem relabel_deficit (μ : Measure X) (e : X ≃ᵐ X) (mp : MeasurePreserving e μ μ)
    (W : X × X → ℝ) : deficit μ (relabelKernel e W) = deficit μ W := by
  have same (x : X) : degree μ (relabelKernel e W) x = degree μ W (e x) :=
    mp.integral_comp' (fun y => W (e x,y))
  unfold deficit gap
  simp_rw [same]
  exact mp.integral_comp' (fun x => max (1/3-degree μ W x) 0)
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.gap_int
#print axioms SparseHalfSuite.Graphon.Third.deficit_zero
#print axioms SparseHalfSuite.Graphon.Third.deficit_compare
#print axioms SparseHalfSuite.Graphon.Third.relabel_deficit
