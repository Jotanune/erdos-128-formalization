import Rigidity_MeasurableTraces

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
variable {X T : Type*} [MeasurableSpace X]

def positiveRows (μ : Measure X) (r : X → T) : Set T := {t | 0 < μ {x | r x = t}}
def pairedRows (μ : Measure X) (r : X → T) (flip : T → T) : Set T :=
  positiveRows μ r ∩ flip ⁻¹' positiveRows μ r

theorem countable_rows (μ : Measure X) [SFinite μ] {r : X → T}
    (hm : ∀ t, MeasurableSet {x | r x = t}) : (positiveRows μ r).Countable := by
  apply Measure.countable_meas_pos_of_disjoint_iUnion hm
  intro s t h
  exact disjoint_left.mpr fun _ hs ht => h (hs.symm.trans ht)

theorem measurable_paired_region (μ : Measure X) [SFinite μ] {r : X → T}
    (hm : ∀ t, MeasurableSet {x | r x = t}) (flip : T → T) :
    (pairedRows μ r flip).Countable ∧ MeasurableSet (r ⁻¹' pairedRows μ r flip) := by
  have hc : (pairedRows μ r flip).Countable := (countable_rows μ hm).mono inter_subset_left
  refine ⟨hc, ?_⟩
  have eq : r ⁻¹' pairedRows μ r flip = ⋃ t ∈ pairedRows μ r flip, {x | r x = t} := by
    ext x; simp
  rw [eq]
  exact MeasurableSet.biUnion hc fun t _ => hm t

/-- Diffuse rows paired with an atom are a countable union of null exceptional fibres. -/
theorem unpaired_target_null (μ : Measure X) [SFinite μ] {r : X → T}
    (hm : ∀ t, MeasurableSet {x | r x = t}) {flip : T → T} (inv : Function.Involutive flip) :
    ∀ᵐ x ∂μ, r x ∉ pairedRows μ r flip → μ {y | r y = flip (r x)} = 0 := by
  haveI : Countable (positiveRows μ r) := (countable_rows μ hm).to_subtype
  have avoid (t : positiveRows μ r) :
      ∀ᵐ x ∂μ, μ {y | r y = flip t.val} = 0 → r x ≠ flip t.val := by
    by_cases h : μ {y | r y = flip t.val} = 0
    · have h' : ∀ᵐ x ∂μ, r x ≠ flip t.val := by simpa [ae_iff] using h
      exact h'.mono fun _ ne _ => ne
    · exact Eventually.of_forall fun _ z => False.elim (h z)
  filter_upwards [ae_all_iff.mpr avoid] with x hx
  intro hu
  by_contra h
  have target : flip (r x) ∈ positiveRows μ r := lt_of_le_of_ne (zero_le _) (Ne.symm h)
  have miss : r x ∉ positiveRows μ r := fun hr => hu ⟨hr,target⟩
  have null : μ {y | r y = r x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp miss)
  have avoid' := hx ⟨flip (r x),target⟩
  simp only [inv (r x)] at avoid'
  exact avoid' null rfl

theorem isolated_remainder (μ : Measure X) [SFinite μ] {r : X → T}
    (hm : ∀ t, MeasurableSet {x | r x = t}) {flip : T → T} (inv : Function.Involutive flip)
    {E : X → X → Prop} (hedge : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, E x y → r y = flip (r x)) :
    ∀ᵐ x ∂μ, r x ∉ pairedRows μ r flip → ∀ᵐ y ∂μ, ¬ E x y := by
  filter_upwards [unpaired_target_null μ hm inv, hedge] with x hx edges
  intro out
  have miss : ∀ᵐ y ∂μ, r y ≠ flip (r x) := by simpa [ae_iff] using hx out
  filter_upwards [miss,edges] with y hy he
  exact fun e => hy (he e)

end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.countable_rows
#print axioms SparseHalfSuite.Graphon.measurable_paired_region
#print axioms SparseHalfSuite.Graphon.unpaired_target_null
#print axioms SparseHalfSuite.Graphon.isolated_remainder

