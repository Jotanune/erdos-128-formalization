import Rigidity_HexagonTwoWitness
import Rigidity_HexagonSingleWitness
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction
noncomputable section

theorem opposing : ∀ i j,across i j → ∃ k,(i=first k ∧ j=last k) ∨ (i=last k ∧ j=first k) := by decide +kernel

theorem saturated_cycle_cost (g : WindowGraph) (w : V g.Sites) (law : capacities w) (pos : ∀ i,0<w i)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    (t : Fin 6→g.Sites) (lab : ∀ i j,j∈near i ↔ g.rel (t i) (t j)) (two : ∀ x,(trace g.rel t x).card=2) :
    beta (matrixOf g.rel) w≤23/1152 := by
  classical
  obtain ⟨φ,m,d,off⟩:=some_opposite_absent g w law pos reg high t lab two
  have shape (x) : trace g.rel t x=patterns (φ x) := by ext i;simpa [trace] using (m.trace i x).symm
  by_cases a : RealEdge g.rel φ (d+1) <;> by_cases b : RealEdge g.rel φ (d+2)
  · exact Two.two_opposite_cost g w law pos reg high m lab d off a b
  · apply single_opposite_cost g w law pos reg high m lab (d+1) a
    · simpa only [(rotation d).1] using b
    · simpa only [(rotation d).2.1] using off
  · apply single_opposite_cost g w law pos reg high m lab (d+2) b
    · simpa only [(rotation d).2.2.1] using off
    · simpa only [(rotation d).2.2.2] using a
  · have none (i : Fin 3) : ¬RealEdge g.rel φ i := by
      rcases (by decide : ∀ i d : Fin 3,i=d ∨ i=d+1 ∨ i=d+2) i d with eq|eq|eq <;> rw [eq] <;> assumption
    apply le_trans (cost g w law reg high t (fun i j=>(cycle_neighbours i j).symm.trans (lab i j)) two _)
    · norm_num
    · intro i j ij x y xi yj hit
      have tx:=canonical.1 ((shape x).symm.trans xi)
      have ty:=canonical.1 ((shape y).symm.trans yj)
      obtain ⟨k,⟨ei,ej⟩|⟨ei,ej⟩⟩:=opposing i j ij
      · exact none k ⟨⟨x,tx.trans ei⟩,⟨y,ty.trans ej⟩,hit⟩
      · exact none k ⟨⟨y,ty.trans ej⟩,⟨x,tx.trans ei⟩,g.sym hit⟩

theorem first_catalogue_cost (g : WindowGraph) (w : V g.Sites) (law : capacities w) (pos : ∀ i,0<w i)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    (t : Fin 12→g.Sites) (lab : ∀ i j,j∈FirstOccurrence.neighbours i ↔ g.rel (t i) (t j))
    (four : ∀ x,(univ.filter (fun j=>g.rel (t j) x)).card=4) : beta (matrixOf g.rel) w≤23/1152 := by
  obtain ⟨v,hv,sat⟩:=FirstOccurrence.regular_six_witness g.sym g.loopless g.tri w pos reg high t lab four
  exact saturated_cycle_cost g w law pos reg high v (fun i j=>(cycle_neighbours i j).trans (hv i j)) sat
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.opposing
#print axioms SparseHalfSuite.Graphon.Hexagon.saturated_cycle_cost
#print axioms SparseHalfSuite.Graphon.Hexagon.first_catalogue_cost
