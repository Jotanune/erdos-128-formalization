import Rigidity_Fubini

open MeasureTheory Set Filter
open scoped symmDiff
namespace SparseHalfSuite.Graphon
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
abbrev MeasSet (Y : Type*) [MeasurableSpace Y] := {s : Set Y // MeasurableSet s}

def traceRel (ν : Measure Y) : Setoid (MeasSet Y) where
  r s t := (s.val : Set Y) =ᵐ[ν] t.val
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev Trace (ν : Measure Y) := Quotient (traceRel ν)
def traceOf (ν : Measure Y) (s : MeasSet Y) : Trace ν := Quotient.mk _ s

def flipTrace (ν : Measure Y) : Trace ν → Trace ν :=
  Quotient.map (fun s : MeasSet Y => ⟨s.valᶜ, s.property.compl⟩)
    (fun s t h => show s.valᶜ =ᵐ[ν] t.valᶜ from
      (show s.val =ᵐ[ν] t.val from h).mono fun _ eq => congrArg Not eq)

theorem flip_involution (ν : Measure Y) : Function.Involutive (flipTrace ν) := by
  intro t
  induction t using Quotient.inductionOn with
  | _ s =>
    apply Quotient.sound
    change (s.valᶜᶜ : Set Y) =ᵐ[ν] s.val
    rw [compl_compl]

def sectionTrace (ν : Measure Y) {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) : Trace ν :=
  traceOf ν ⟨Prod.mk x ⁻¹' E, measurable_prodMk_left hE⟩

/-- Each row class is measurable, even if the space of all row classes was given no sigma algebra. -/
theorem measurable_fibre (ν : Measure Y) [SFinite ν] {E : Set (X × Y)} (hE : MeasurableSet E)
    (t : Trace ν) : MeasurableSet {x | sectionTrace ν hE x = t} := by
  induction t using Quotient.inductionOn with
  | _ s =>
    let diff := E ∆ (Prod.snd ⁻¹' s.val)
    have md : MeasurableSet diff := hE.symmDiff (measurable_snd s.property)
    have m := measurable_measure_prodMk_left (ν := ν) md
    convert (measurableSet_singleton (0 : ENNReal)).preimage m using 1
    ext x
    change Quotient.mk (traceRel ν) _ = Quotient.mk _ s ↔ ν (Prod.mk x ⁻¹' diff) = 0
    rw [Quotient.eq]
    exact measure_symmDiff_eq_zero_iff.symm

end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.flip_involution
#print axioms SparseHalfSuite.Graphon.measurable_fibre

