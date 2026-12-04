import Rigidity_KernelPairedModel

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def traceComplement {A : Set X} (ha : MeasurableSet A) (s : MeasSet X) : MeasSet X :=
  ⟨A \ s.val, ha.diff s.property⟩

theorem relative_flip (μ : Measure X) {A : Set X} (ha : MeasurableSet A) (s : MeasSet X) :
    traceOf (μ.restrict A) (traceComplement ha s) = flipTrace _ (traceOf _ s) := by
  apply Quotient.sound
  change (A \ s.val : Set X) =ᵐ[μ.restrict A] s.valᶜ
  filter_upwards [ae_restrict_mem ha] with x hx
  exact propext ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩

theorem inside_rep (μ : Measure X) {A : Set X} (ha : MeasurableSet A) (t : Trace (μ.restrict A)) :
    ∃ s : MeasSet X, s.val ⊆ A ∧ traceOf (μ.restrict A) s = t ∧ μ.real s.val = traceMass (μ.restrict A) t := by
  induction t using Quotient.inductionOn with
  | _ k =>
    refine ⟨⟨k.val ∩ A,k.property.inter ha⟩,inter_subset_right,?_,(measureReal_restrict_apply k.property).symm⟩
    apply Quotient.sound
    change (k.val ∩ A : Set X) =ᵐ[μ.restrict A] k.val
    filter_upwards [ae_restrict_mem ha] with x hx
    exact propext ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩

theorem outside_weight (μ : Measure X) {W : X × X → ℝ} (hm : Measurable W) (A : Set X) (s : MeasSet X)
    [IsFiniteMeasure μ] :
    μ.real (outsideFibre μ hm A s) = fibreWeight (μ.restrict Aᶜ)
      (sectionTrace (μ.restrict A) (measurable_edges hm)) (traceOf _ s) := by
  unfold outsideFibre fibreWeight
  rw [measureReal_restrict_apply (measurable_fibre _ _ _), inter_comm]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.relative_flip
#print axioms SparseHalfSuite.Graphon.inside_rep
#print axioms SparseHalfSuite.Graphon.outside_weight

