import Rigidity_SecondActive
import Rigidity_SecondPalette
import Rigidity_FiniteColourCost
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section

theorem physical_colour (g : WindowGraph) (w : V g.Sites) (law : capacities w) (positive : ∀ i,0<w i)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    {t : Fin 12→g.Sites} {φ : g.Sites→Fin 25} (m : PatternMap g.rel t φ)
    (noExclusive : ∀ i x y,φ x=left i → φ y=right i → ¬g.rel x y)
    (missing : (∀ x y,φ x=6 → φ y=14 → ¬g.rel x y) ∨ (∀ x y,φ x=5 → φ y=15 → ¬g.rel x y)) :
    beta (matrixOf g.rel) w≤1/54 := by
  have rest x : φ x∈remaining := absent_labels _ (fun i=>empty_unjoined_pair g.sym m w law positive reg high i (noExclusive i) x)
  have of_table (c : Fin 25→Fin 3) (a b : Fin 25)
      (tab : ∀ i∈remaining,∀ j∈remaining,c i=c j → Disjoint (pattern i) (pattern j) → missingPair a b i j)
      (miss : ∀ x y,φ x=a → φ y=b → ¬g.rel x y) : beta (matrixOf g.rel) w≤1/54 := by
    apply finite_regular_colour g w law reg high (c∘φ)
    intro x y he edge
    rcases tab _ (rest x) _ (rest y) he (m.edge x y edge) with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact miss x y hx hy edge
    · exact miss y x hy hx (g.sym edge)
  exact missing.elim (of_table colA 6 14 colour_a) (of_table colB 5 15 colour_b)

end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.physical_colour

