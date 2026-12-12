import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Rigidity_MeasurablePairs

open MeasureTheory Set Filter
open scoped symmDiff
namespace SparseHalfSuite.Graphon
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable family with a positive essential separation has atomic row law. -/
theorem separated_rows (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν] [IsSeparable ν]
    {E : Set (X × Y)} (me : MeasurableSet E) {gap : ℝ} (pos : 0 < gap)
    (sep : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, sectionTrace ν me x ≠ sectionTrace ν me y →
      gap ≤ ν.real ((Prod.mk x ⁻¹' E) ∆ (Prod.mk y ⁻¹' E))) :
    ∀ᵐ x ∂μ, sectionTrace ν me x ∈ positiveRows μ (sectionTrace ν me) := by
  classical
  obtain ⟨A, count, dense⟩ := exists_countable_measureDense ν
  haveI : Countable A := count.to_subtype
  let row (x : X) := Prod.mk x ⁻¹' E
  let cell (t : A) := {x : X | ν.real (row x ∆ t.val) < gap/3}
  have live (t : A) : ∀ᵐ x ∂μ, x ∈ cell t → μ (cell t) ≠ 0 := by
    by_cases h : μ (cell t) = 0
    · have ex : ∀ᵐ x ∂μ, x ∉ cell t := by simpa [ae_iff] using h
      exact ex.mono fun _ n h' => (n h').elim
    · exact Eventually.of_forall fun _ _ => h
  filter_upwards [ae_all_iff.mpr live,sep] with x allx hx
  obtain ⟨t, ht, near⟩ := dense.approx (row x) (measurable_prodMk_left me)
    (measure_ne_top _ _) (gap/3) (by linarith)
  have xc : x ∈ cell ⟨t,ht⟩ := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 near |>
    fun h => by simpa [cell, ENNReal.toReal_ofReal (show 0 ≤ gap/3 by linarith)] using h
  have incl : cell ⟨t,ht⟩ ≤ᵐ[μ] {y | sectionTrace ν me y = sectionTrace ν me x} := by
    filter_upwards [hx] with y hy yc
    by_contra ne
    have low := hy (Ne.symm ne)
    have triangle := measureReal_symmDiff_le (μ := ν) (s := row x) (t := t) (row y)
    rw [symmDiff_comm t (row y)] at triangle
    change ν.real (row x ∆ t) < gap/3 at xc
    change ν.real (row y ∆ t) < gap/3 at yc
    change gap ≤ ν.real (row x ∆ row y) at low
    linarith
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (allx ⟨t,ht⟩ xc)) (measure_mono_ae incl)

end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.separated_rows
