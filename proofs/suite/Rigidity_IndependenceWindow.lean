import Rigidity_GraphonWindow

open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction FiniteCheck
noncomputable section

def WindowGraph.alpha (g : WindowGraph) (w : V g.Sites) :=
  sSup ((value w) '' {S : Finset g.Sites | Independent g.rel S})

theorem WindowGraph.alpha_witness (g : WindowGraph) (w : V g.Sites) :
    ∃ S : Finset g.Sites, Independent g.rel S ∧ value w S=g.alpha w := by
  classical
  let allowed := Finset.univ.filter (Independent g.rel)
  have init : Independent g.rel (∅ : Finset g.Sites) := by simp [Independent]
  have present : (∅ : Finset g.Sites) ∈ allowed := mem_filter.mpr ⟨mem_univ _,init⟩
  obtain ⟨S,member,top⟩ := exists_max_image allowed (value w) ⟨_,present⟩
  have good := (mem_filter.mp member).2
  have greatest : IsGreatest ((value w) '' {J : Finset g.Sites | Independent g.rel J}) (value w S) := by
    refine ⟨⟨S,good,rfl⟩,?_⟩
    rintro _ ⟨J,h,rfl⟩
    exact top J (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact ⟨S,good,greatest.csSup_eq.symm⟩

/-- Independence window in terms of the normalized weighted independence number.
Its radius is existential. The finite inputs use ordinary unweighted even graphs. -/
theorem independence_window_at_two_fifths (compactness : AlignedCompactness) (sample : FiniteCutApproximation)
    (razborov : DiscreteCompletion) (pentagon : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Pentagon.adjacent) η)
    (petersen : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Petersen.adjacent) η) :
    ∃ ε : ℝ,0<ε ∧ ∀ (g : WindowGraph) (w : V g.Sites), capacities w →
      2/5-ε ≤ g.alpha w → beta (matrixOf g.rel) w ≤ 1/50 := by
  obtain ⟨ε,pos,work⟩ := weighted_independence_window compactness sample razborov pentagon petersen
  refine ⟨ε,pos,fun g w cap near => ?_⟩
  obtain ⟨S,ind,h⟩ := g.alpha_witness w
  exact work g w cap S ind (h ▸ near)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.WindowGraph.alpha_witness
#print axioms SparseHalfSuite.Graphon.independence_window_at_two_fifths

