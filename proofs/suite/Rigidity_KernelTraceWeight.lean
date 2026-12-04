import Rigidity_KernelFibreMass
import Rigidity_KernelOrientation

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def traceMass (ν : Measure X) : Trace ν → ℝ :=
  Quotient.lift (fun s : MeasSet X => ν.real s.val)
    (fun s t h => congrArg ENNReal.toReal (measure_congr (show s.val =ᵐ[ν] t.val from h)))

theorem mass_flip (ν : Measure X) [IsFiniteMeasure ν] (t : Trace ν) :
    traceMass ν t + traceMass ν (flipTrace ν t) = ν.real univ := by
  induction t using Quotient.inductionOn with
  | _ s => exact measureReal_add_measureReal_compl s.property

theorem positive_class_floor {Y Z : Type} [MeasurableSpace Y] (μ : Measure Y) (r : Y → Z)
    (w : Z → ℝ) {a : ℝ} (low : ∀ᵐ x ∂μ, a ≤ w (r x)) {t : Z} (pos : t ∈ positiveRows μ r) : a ≤ w t := by
  by_contra miss
  have off : ∀ᵐ x ∂μ, r x ≠ t := low.mono fun _ h eq => miss (eq ▸ h)
  have zero : μ {x | r x = t} = 0 := by simpa only [ae_iff,not_not] using off
  exact (ne_of_gt pos) zero

theorem paired_trace_mass (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (A : Set X) (mass : μ.real A = 2/5)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W))
    {t : Trace (μ.restrict A)}
    (paired : t ∈ pairedRows (μ.restrict Aᶜ) (sectionTrace (μ.restrict A) (measurable_edges hm)) (flipTrace _)) :
    traceMass (μ.restrict A) t = 1/5 := by
  let r := sectionTrace (μ.restrict A) (measurable_edges hm)
  have a := positive_class_floor (μ.restrict Aᶜ) r (traceMass (μ.restrict A)) (a := 1/5) low paired.1
  have b := positive_class_floor (μ.restrict Aᶜ) r (traceMass (μ.restrict A)) (a := 1/5) low paired.2
  have total := mass_flip (μ.restrict A) t
  rw [measureReal_restrict_apply_univ,mass] at total
  linarith

theorem fibre_cap_from_trace (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0) {A : Set X} (ind : stableSet μ W A)
    (maximum : ∀ S, stableSet μ W S → μ.real S ≤ μ.real A) (t : Trace (μ.restrict A))
    (size : 0 < traceMass (μ.restrict A) t) :
    (μ.restrict Aᶜ).real {x | sectionTrace (μ.restrict A) (measurable_edges hm) x = t} ≤ traceMass (μ.restrict A) t := by
  induction t using Quotient.inductionOn with
  | _ s =>
    let k : MeasSet X := ⟨s.val ∩ A,s.property.inter ind.1⟩
    have same : traceOf (μ.restrict A) s = traceOf (μ.restrict A) k := by
      apply Quotient.sound
      change s.val =ᵐ[μ.restrict A] (s.val ∩ A : Set X)
      filter_upwards [ae_restrict_mem ind.1] with x hx
      exact propext ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
    have measure : traceMass (μ.restrict A) (traceOf (μ.restrict A) s) = μ.real k.val :=
      measureReal_restrict_apply s.property
    have positive : μ k.val ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).mp (ne_of_gt (size.trans_eq measure))
    have cap := fibre_mass_le μ hm hw sy ht ind maximum k inter_subset_right positive
    change (μ.restrict Aᶜ).real {x | sectionTrace _ (measurable_edges hm) x = traceOf _ s} ≤ traceMass _ (traceOf _ s)
    rw [measure,same,measureReal_restrict_apply (measurable_fibre _ _ _),inter_comm]
    exact cap

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.mass_flip
#print axioms SparseHalfSuite.Graphon.positive_class_floor
#print axioms SparseHalfSuite.Graphon.paired_trace_mass
#print axioms SparseHalfSuite.Graphon.fibre_cap_from_trace

