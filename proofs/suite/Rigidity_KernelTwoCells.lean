import Rigidity_KernelCellLabels
import Rigidity_KernelUnrelated

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem trace_grid (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (s t : MeasSet X)
    (sa : s.val ⊆ A) (ta : t.val ⊆ A) (ma : μ.real A = 2/5)
    (ms : μ.real s.val = 1/5) (mt : μ.real t.val = 1/5) :
    let z := μ.real (s.val ∩ t.val)
    μ.real (A \ (s.val ∪ t.val)) = z ∧ μ.real (s.val \ t.val) = 1/5-z ∧ μ.real (t.val \ s.val) = 1/5-z := by
  dsimp only
  have x := measureReal_diff_add_inter (μ := μ) (s := s.val) t.property
  have y := measureReal_diff_add_inter (μ := μ) (s := t.val) s.property
  rw [inter_comm t.val s.val] at y
  have u := measureReal_union_add_inter (μ := μ) (s := s.val) t.property
  rw [measureReal_diff (union_subset sa ta) (s.property.union t.property)]
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Two unrelated exterior classes can be bought together when the common trace
occupies at least one quarter of the maximum independent set. -/
theorem diagonal_purchase (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ind : stableSet μ W A) (mass : μ.real A = 2/5)
    (alpha : ∀ S, stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50 ≤ kernelBeta μ W)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W))
    (s t : MeasSet X) (sa : s.val ⊆ A) (ta : t.val ⊆ A)
    (ms : μ.real s.val = 1/5) (mt : μ.real t.val = 1/5)
    (distinct : traceOf (μ.restrict A) s ≠ traceOf _ t)
    (apart : traceOf (μ.restrict A) t ≠ flipTrace _ (traceOf _ s))
    (diagonal : 1/10 ≤ μ.real (s.val ∩ t.val)) :
    μ.real (outsideFibre μ hm A s) + μ.real (outsideFibre μ hm A t) ≤ 1/5 := by
  let P := outsideFibre μ hm A s
  let Q := outsideFibre μ hm A t
  let z := μ.real (s.val ∩ t.val)
  have pm : MeasurableSet P := ind.1.compl.inter (measurable_fibre _ _ _)
  have qm : MeasurableSet Q := ind.1.compl.inter (measurable_fibre _ _ _)
  have ap : Disjoint A P := disjoint_left.mpr fun _ a p => p.1 a
  have aq : Disjoint A Q := disjoint_left.mpr fun _ a q => q.1 a
  have pq : Disjoint P Q := disjoint_left.mpr fun _ p q => distinct (p.2.symm.trans q.2)
  let c := cellMap A P Q s.val t.val
  have hc := measurable_cellMap ind.1 pm qm s.property t.property ap aq pq sa ta
  have outer := unrelated_fibres μ hm hw ht ind.1 mass low s t apart
  have dom := cell_domination μ hw sy ind outer (fibre_gate μ hm ind.1 s) (fibre_gate μ hm ind.1 t)
  have grid := trace_grid μ s t sa ta mass ms mt
  apply measured_purchase μ c hc hm hw dom alpha beta (z := z) (h := 1/5-z) _ diagonal (by ring)
  intro i
  unfold partMass
  change μ.real (block (cellMap A P Q s.val t.val) i.castSucc) = _
  rw [cell_preimages A P Q s.val t.val ap aq pq sa ta]
  fin_cases i
  · rfl
  · rfl
  · exact grid.1
  · exact grid.2.1
  · exact grid.2.2
  · rfl

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.trace_grid
#print axioms SparseHalfSuite.Graphon.diagonal_purchase

