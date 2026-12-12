import Rigidity_ThreeCoverWindow
open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section

/-- Finite graph regularity need only hold asymptotically. A proper
three-colouring itself supplies the three large marked independent sets. -/
theorem three_colour_window (compactness : KernelCutCompactness) (counting : StarBookCounting)
    {b : ℝ} (strict : 1/54<b) :
    ∃ ε : ℝ,0<ε ∧ ∀ U : ℝ×ℝ→ℝ, AdmissibleKernel U →
      (∀ᵐ x ∂levelMeasure,1/3-ε≤degree levelMeasure U x) → kernelAlpha levelMeasure U≤1/3+ε →
      ∀ c : ℝ→Fin 3, (∀ j,stableSet levelMeasure U (block c j)) → kernelBeta levelMeasure U<b := by
  obtain ⟨η,pos,win⟩:=three_mark_window compactness counting strict
  refine ⟨η/2,by positivity,?_⟩
  intro U hu low high c col
  have sm:=finite_label_integral levelMeasure c (fun j=>(col j).1) (fun _=>1)
  simp [Fin.sum_univ_three] at sm
  change 1=levelMeasure.real (block c 0)+levelMeasure.real (block c 1)+levelMeasure.real (block c 2) at sm
  have top j := (independent_le_alpha levelMeasure (col j)).trans high
  apply win U hu (low.mono fun _ hx=>by linarith only [hx,pos]) (by linarith only [high,pos]) (block c) col
  · intro j;fin_cases j
    · change 1/3-η≤levelMeasure.real (block c 0);linarith only [sm,top 1,top 2]
    · change 1/3-η≤levelMeasure.real (block c 1);linarith only [sm,top 0,top 2]
    · change 1/3-η≤levelMeasure.real (block c 2);linarith only [sm,top 0,top 1]
  · apply Eventually.of_forall;intro x
    unfold multiplicity;rw [Fin.sum_univ_three]
    generalize cv : c x=v
    fin_cases v <;> simp [block,Set.indicator,cv]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.three_colour_window
