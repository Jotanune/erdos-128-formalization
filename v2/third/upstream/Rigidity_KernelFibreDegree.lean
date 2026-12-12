import Rigidity_KernelNeighbourRows
import Rigidity_KernelTraceReps

open MeasureTheory Set Filter
open scoped Classical
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem fibre_degree (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) (bin : ∀ p,W p=0 ∨ W p=1)
    {A : Set X} (ha : MeasurableSet A) (s : MeasSet X) (B : MeasSet X)
    (sub : B.val ⊆ outsideFibre μ hm A s) :
    ∀ᵐ x ∂(μ.restrict A), degree (μ.restrict B.val) W x = if x ∈ s.val then μ.real B.val else 0 := by
  classical
  have sm : Measurable (shade s.val) := shade_measurable s.property
  have rect : MeasurableSet {p : X × X | p.1 ∈ B.val → p.2 ∈ A → W p=shade s.val p.2} := by
    have eq : {p : X × X | p.1 ∈ B.val → p.2 ∈ A → W p=shade s.val p.2} =
        (B.val ×ˢ A)ᶜ ∪ {p | W p=shade s.val p.2} := by ext p;simp;tauto
    rw [eq];exact (B.property.prod ha).compl.union (measurableSet_eq_fun hm (sm.comp measurable_snd))
  have val : ∀ᵐ p ∂(μ.prod μ),p.1 ∈ B.val → p.2 ∈ A → W p=shade s.val p.2 := by
    apply (Measure.ae_prod_iff_ae_ae rect).mpr
    apply Eventually.of_forall
    intro x
    by_cases inB : x ∈ B.val
    · filter_upwards [fibre_sections μ hm ha s (sub inB)] with y h
      intro _ a
      by_cases yes : y ∈ s.val
      · have one := (bin (x,y)).resolve_left (ne_of_gt ((h a).mpr yes))
        simp [one,shade,yes]
      · have zero := (bin (x,y)).resolve_right fun v => yes ((h a).mp (v ▸ zero_lt_one))
        simp [zero,shade,yes]
    · exact Eventually.of_forall fun _ h => False.elim (inB h)
  have swap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae val
  have both : ∀ᵐ p ∂(μ.prod μ),p.1 ∈ A → p.2 ∈ B.val → W p=shade s.val p.1 :=
    (sy.and swap).mono fun _ ⟨eq,h⟩ a b => eq.trans (h b a)
  apply (ae_restrict_iff' ha).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod both] with x hx
  intro a
  have eq : (fun y => W (x,y)) =ᵐ[μ.restrict B.val] fun _ => shade s.val x :=
    (ae_restrict_iff' B.property).mpr (hx.mono fun _ h => h a)
  unfold degree
  rw [integral_congr_ae eq,integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
  by_cases h : x ∈ s.val <;> simp [shade,h]

theorem matched_degree (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) (bin : ∀ p,W p=0 ∨ W p=1)
    {A : Set X} (ha : MeasurableSet A) (s : MeasSet X) (B C : MeasSet X)
    (b : B.val ⊆ outsideFibre μ hm A s) (c : C.val ⊆ outsideFibre μ hm A (traceComplement ha s))
    (eq : μ.real B.val=μ.real C.val) :
    ∀ᵐ x ∂(μ.restrict A), degree (μ.restrict B.val) W x+degree (μ.restrict C.val) W x=μ.real B.val := by
  filter_upwards [ae_restrict_mem ha,fibre_degree μ hm sy bin ha s B b,
    fibre_degree μ hm sy bin ha (traceComplement ha s) C c] with x ax hb hc
  by_cases h : x ∈ s.val <;> simp [hb,hc,h,traceComplement,ax,eq]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.fibre_degree
#print axioms SparseHalfSuite.Graphon.matched_degree

