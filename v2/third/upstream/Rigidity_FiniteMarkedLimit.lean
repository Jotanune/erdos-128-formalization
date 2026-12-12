import Rigidity_FinitePresentation
import Rigidity_PatternStep
import Rigidity_ThreeColourWindow
open MeasureTheory Set Filter R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

/-- A fixed tuple of 3m vertex occurrences may have repetitions. An upper
bound of m on the number of neighbours in the tuple survives as exact
multiplicity in a regular limit along a single subsequence. -/
theorem finite_marked_limit {J : Type} [Fintype J] (compactness : KernelCutCompactness)
    (counting : StarBookCounting) {m : ℕ} (size : Fintype.card J=3*m) {b : ℝ}
    (seq : ∀ η : ℝ,0<η → ∃ (g : WindowGraph) (w : V g.Sites),capacities w ∧
        (∀ i,1/3-η≤row (matrixOf g.rel) w i) ∧
        (∀ S : Finset g.Sites,Independent g.rel S → value w S≤1/3+η) ∧ b<beta (matrixOf g.rel) w ∧
        ∃ roots : J→g.Sites,∀ v,(Finset.univ.filter (fun j=>g.rel (roots j) v)).card≤m) :
    ∃ W : ℝ×ℝ→ℝ,AdmissibleKernel W ∧ (∀ᵐ x ∂levelMeasure,degree levelMeasure W x=1/3) ∧
      kernelAlpha levelMeasure W=1/3 ∧ b≤kernelBeta levelMeasure W ∧
      ∃ B : J→MeasSet ℝ,(∀ j,stableSet levelMeasure W (B j).val ∧ levelMeasure.real (B j).val=1/3) ∧
        ∀ᵐ x ∂levelMeasure,multiplicity (fun j=>(B j).val) x=(m:ℝ) := by
  apply marked_third_limit compactness counting size
  intro η positive
  obtain ⟨g,w,hw,low,high,bad,roots,rc⟩:=seq η positive
  obtain ⟨P⟩:=finite_presentation g w hw
  obtain ⟨adm,degree,alpha,cost⟩:=finite_pattern_step P low high
  obtain ⟨D,stable,masses,overlap⟩:=finite_marked_neighbours P roots (fun j=>low _) rc
  exact ⟨_,adm,degree,alpha,bad.trans_eq cost.symm,D,stable,masses,Eventually.of_forall overlap⟩

/-- The order and the capacity vector vary freely in this finite consequence
of the graphon three-colour window. The radius is existential. -/
theorem finite_three_colour_window (compactness : KernelCutCompactness) (counting : StarBookCounting)
    {b : ℝ} (strict : 1/54<b) :
    ∃ ε : ℝ,0<ε ∧ ∀ (g : WindowGraph) (w : V g.Sites),capacities w →
      (∀ i,1/3-ε≤row (matrixOf g.rel) w i) →
      (∀ S : Finset g.Sites,Independent g.rel S → value w S≤1/3+ε) →
      ∀ c : g.Sites→Fin 3, (∀ i j,c i=c j → ¬g.rel i j) → beta (matrixOf g.rel) w<b := by
  obtain ⟨ε,pos,win⟩:=three_colour_window compactness counting strict
  refine ⟨ε,pos,?_⟩
  intro g w hw low high c colours
  obtain ⟨P⟩:=finite_presentation g w hw
  obtain ⟨adm,degree,alpha,cost⟩:=finite_pattern_step P low high
  rw [←cost]
  apply win _ adm degree alpha (c∘P.label)
  intro k
  refine ⟨((measurable_of_countable c).comp P.meas) (measurableSet_singleton k),Eventually.of_forall ?_⟩
  intro p l r
  change c (P.label p.1)=k at l;change c (P.label p.2)=k at r
  simp [WindowGraph.step,matrixOf,colours _ _ (l.trans r.symm)]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_marked_limit
#print axioms SparseHalfSuite.Graphon.finite_three_colour_window
