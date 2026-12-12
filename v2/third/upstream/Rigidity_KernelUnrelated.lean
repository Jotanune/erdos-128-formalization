import Rigidity_KernelTraceWeight

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem fibre_gate (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ} (hm : Measurable W)
    {A : Set X} (ha : MeasurableSet A) (s : MeasSet X) :
    ∀ᵐ p ∂(μ.prod μ), p.1 ∈ outsideFibre μ hm A s → p.2 ∈ A → 0 < W p → p.2 ∈ s.val := by
  let F := outsideFibre μ hm A s
  have mf : MeasurableSet F := ha.compl.inter (measurable_fibre _ _ _)
  have no : noEdges μ W F (A \ s.val) := by
    apply (noEdges_sections μ hm mf (ha.diff s.property)).mpr
    apply Eventually.of_forall
    intro x
    by_cases h : x ∈ F
    · exact (fibre_sections μ hm ha s h).mono fun _ row _ z edge => z.2 ((row z.1).mp edge)
    · exact Eventually.of_forall fun _ f => False.elim (h f)
  filter_upwards [no] with p hp
  intro f a edge
  by_contra miss
  exact hp f ⟨a,miss⟩ edge

theorem unrelated_fibres (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ} (hm : Measurable W)
    (hw : ∀ p, W p ∈ Icc 0 1) (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ha : MeasurableSet A) (mass : μ.real A = 2/5)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W))
    (s t : MeasSet X) (diff : traceOf (μ.restrict A) t ≠ flipTrace _ (traceOf _ s)) :
    let V := outsideFibre μ hm A s ∪ outsideFibre μ hm A t
    noEdges μ W V V := by
  let ν := μ.restrict A
  let a := traceOf ν s
  let b := traceOf ν t
  let V := outsideFibre μ hm A s ∪ outsideFibre μ hm A t
  have vm : MeasurableSet V := (ha.compl.inter (measurable_fibre _ _ _)).union (ha.compl.inter (measurable_fibre _ _ _))
  have pos : ν univ ≠ 0 := by
    apply (measureReal_ne_zero_iff (measure_ne_top _ _)).mp
    dsimp [ν];rw [measureReal_restrict_apply_univ,mass];norm_num
  have apart : a ≠ flipTrace ν b := fun eq => diff (by change b = flipTrace ν a; rw [eq,flip_involution ν b])
  have out {x} (h : x ∈ V) : x ∈ Aᶜ := h.elim And.left And.left
  let r := sectionTrace ν (measurable_edges hm)
  have tags {x} (h : x ∈ V) : r x = a ∨ r x = b := h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  apply (noEdges_sections μ hm vm vm).mpr
  filter_upwards [(ae_restrict_iff' ha.compl).mp (exterior_edges μ hm hw ht A mass low)] with x hx
  by_cases inX : x ∈ V
  · filter_upwards [(ae_restrict_iff' ha.compl).mp (hx (out inX))] with y hy
    intro _ inY e
    have comp : r y = flipTrace ν (r x) := (hy (out inY) e).1
    rcases tags inX with a'|b' <;> rcases tags inY with c'|d'
    · exact flip_no_fixed ν pos a (by rwa [a',c',eq_comm] at comp)
    · exact diff (by rwa [a',d'] at comp)
    · exact apart (by rwa [b',c'] at comp)
    · exact flip_no_fixed ν pos b (by rwa [b',d',eq_comm] at comp)
  · exact Eventually.of_forall fun _ h => False.elim (inX h)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.fibre_gate
#print axioms SparseHalfSuite.Graphon.unrelated_fibres

