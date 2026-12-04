import Main_ColoredSimultaneousLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section

def allowedIndependent (a : MarkedSix) : Prop:=legalAux a ∧
  ∀ i j,a.2 i=true → a.2 j=true → a.1.2 i j=false

theorem admissible_marked_draw {I : Type} [Fintype I] [DecidableEq I] (E : I→I→Prop) [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : PathStructure.TriangleFree E) (S : Finset I)
    (w : V I) (hw : capacities w) (u : Fin 6→I) :
    allowedIndependent (markObservation E S (majorityMark (matrixOf E) w S) u) := by
  let A:=matrixOf E
  let U:=majorityMark A w S
  have out : U⊆Sᶜ:=filter_subset _ _
  refine ⟨legal_aux_observation E sy ir tf S U out u,?_⟩
  intro i j m n
  have h:=majority_independent A (Deletion.matrix_triangle E sy ir tf) w hw S (u i) (of_decide_eq_true m) (u j) (of_decide_eq_true n)
  apply decide_eq_false
  intro e
  simp [A,matrixOf,e] at h

theorem independent_draw_cover {I M : Type} [Fintype I] [DecidableEq I] (E : I→I→Prop) [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : PathStructure.TriangleFree E) (S : Finset I)
    (w : V I) (hw : capacities w) (rep : M→MarkedSix)
    (finite_table : ∀ a,allowedIndependent a → ∃ m,∃ p : Equiv.Perm (Fin 6),a=markedPull (rep m) p) :
    ∀ u,∃ m,∃ p : Equiv.Perm (Fin 6),
      markObservation E S (majorityMark (matrixOf E) w S) u=markedPull (rep m) p :=
  fun u=>finite_table _ (admissible_marked_draw E sy ir tf S w hw u)
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.admissible_marked_draw
#print axioms SparseHalfSuite.ColoredCuts.independent_draw_cover
