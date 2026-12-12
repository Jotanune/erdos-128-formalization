import Main_DiscreteCompletion
import Main_RegionalExclusions
import Rigidity_IndependenceWindow
open Finset R3Spectral
namespace SparseHalfSuite
open Cuts Minimum PathStructure DegreeReduction FiniteRows Regular TraceCut
noncomputable section

/-- Exclusion under the two regional tests, including maximum degrees above the working cap. -/
theorem exclusion_from_regional_tests {I : Type} [Fintype I] [DecidableEq I]
    {E : I→I→Prop} [DecidableRel E] {w : V I} (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (hw : capacities w) (positive : ∀ i,0<w i) (region : strictWedge E w)
    (guard :
      (∃ X,orientedMinimum E w X ∧ connectedTest E w X (27/1000)) ∨
      ((∀ X,orientedMinimum E w X → ¬connectedTest E w X (27/1000)) ∧
        ∃ X,orientedMinimum E w X ∧ twoTest E w X)) :
    beta (matrixOf E) w≤152779/6250000 ∧ beta (matrixOf E) w<489/20000 :=
  exclude_without_degree_cap sy ir tf hw positive region Completion.discrete_completion_proved guard

open Graphon FiniteCheck in
theorem independence_window_from_edit_neighbourhoods
    (compactness : AlignedCompactness) (sample : FiniteCutApproximation)
    (pentagon : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Pentagon.adjacent) η)
    (petersen : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Petersen.adjacent) η) :
    ∃ ε : ℝ,0<ε ∧ ∀ (g : WindowGraph) (w : V g.Sites), capacities w →
      2/5-ε ≤ g.alpha w → beta (matrixOf g.rel) w ≤ 1/50 :=
  independence_window_at_two_fifths compactness sample Completion.discrete_completion_proved pentagon petersen
end
end SparseHalfSuite
#print axioms SparseHalfSuite.exclusion_from_regional_tests
#print axioms SparseHalfSuite.independence_window_from_edit_neighbourhoods
