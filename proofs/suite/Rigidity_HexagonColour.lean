import Rigidity_FiniteColourCost
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction
noncomputable section

abbrev Pattern := Finset (Fin 6)
def near : Fin 6→Pattern := ![{5,1},{0,2},{1,3},{2,4},{3,5},{4,0}]
def patterns : Fin 9→Pattern := ![{5,1},{0,2},{1,3},{2,4},{3,5},{4,0},{0,3},{1,4},{2,5}]
def colours : Fin 9→Fin 3 := ![1,2,0,1,2,0,0,1,2]
def across : Fin 9→Fin 9→Prop := fun i j=>i.val<6 ∧ j.val<6 ∧ (i.val+3=j.val ∨ j.val+3=i.val)
instance (i j : Fin 9) : Decidable (across i j) := by unfold across;infer_instance

theorem cycle_neighbours : ∀ i j,j∈near i ↔ j∈({(i+1),(i-1)} : Pattern) := by decide +kernel
theorem catalogue : (univ.powersetCard 2).filter (fun S=>∀ i∈S,Disjoint S (near i))⊆univ.image patterns := by decide +kernel
theorem off_diagonal : ∀ i j,colours i=colours j → Disjoint (patterns i) (patterns j) → across i j := by decide +kernel

def trace {I : Type} (E : I→I→Prop) [DecidableRel E] (t : Fin 6→I) (x : I) := univ.filter (fun j=>E (t j) x)

theorem zero_opposites {I : Type} {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E)
    (tf : TriangleFree E) (t : Fin 6→I) (labelled : ∀ i j,j∈({(i+1),(i-1)} : Pattern) ↔ E (t i) (t j))
    (two : ∀ x,(trace E t x).card=2)
    (none : ∀ i j,across i j → ∀ x y,trace E t x=patterns i → trace E t y=patterns j → ¬E x y) :
    ∃ c : I→Fin 3,∀ x y,c x=c y → ¬E x y := by
  have candidate x : trace E t x∈(univ.powersetCard 2).filter (fun S=>∀ i∈S,Disjoint S (near i)) := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,two x⟩,?_⟩
    intro i hi;apply Finset.disjoint_left.mpr
    intro j hj nj
    exact tf (t i) (t j) x ((labelled i j).mp ((cycle_neighbours i j).mp nj)) (mem_filter.mp hj).2 (sy (mem_filter.mp hi).2)
  have place x : ∃ k,patterns k=trace E t x := by
    obtain ⟨k,_,eq⟩:=mem_image.mp (catalogue (candidate x));exact ⟨k,eq⟩
  choose φ shape using place
  refine ⟨colours∘φ,?_⟩
  intro x y same edge
  have dis : Disjoint (patterns (φ x)) (patterns (φ y)) := by
    rw [shape,shape];apply Finset.disjoint_left.mpr
    intro j hx hy;exact tf (t j) x y (mem_filter.mp hx).2 edge (sy (mem_filter.mp hy).2)
  exact none _ _ (off_diagonal _ _ same dis) x y (shape x).symm (shape y).symm edge

theorem cost (g : WindowGraph) (w : V g.Sites) (law : capacities w) (reg : ∀ i,row (matrixOf g.rel) w i=1/3)
    (high : ∀ S : Finset g.Sites,Independent g.rel S → value w S≤1/3)
    (t : Fin 6→g.Sites) (labelled : ∀ i j,j∈({(i+1),(i-1)} : Pattern) ↔ g.rel (t i) (t j))
    (two : ∀ x,(trace g.rel t x).card=2)
    (none : ∀ i j,across i j → ∀ x y,trace g.rel t x=patterns i → trace g.rel t y=patterns j → ¬g.rel x y) :
    beta (matrixOf g.rel) w≤1/54 := by
  obtain ⟨c,col⟩:=zero_opposites g.sym g.tri t labelled two none
  exact finite_regular_colour g w law reg high c col
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.cycle_neighbours
#print axioms SparseHalfSuite.Graphon.Hexagon.catalogue
#print axioms SparseHalfSuite.Graphon.Hexagon.off_diagonal
#print axioms SparseHalfSuite.Graphon.Hexagon.zero_opposites
#print axioms SparseHalfSuite.Graphon.Hexagon.cost

