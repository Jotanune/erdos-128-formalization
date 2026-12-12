import Rigidity_HexagonSingleSigns
import Rigidity_ThreePartWitness
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction
noncomputable section

def pillar (k : Fin 3) (r : Fin 6):Fin 6:=origin k+(![2,1,5,4,0,3] : Fin 6→Fin 6) r
def siteClass (k : Fin 3) : SecondOccurrence.Site→Fin 9
  | .inl r=>representative (pillar k r)
  | .inr (.inl p)=>endpointLabel k p.1 p.2
  | .inr (.inr _)=>core k
theorem read_row : ∀ k r j,SecondOccurrence.rootIndex r∈SecondOccurrence.pattern (SecondOccurrence.siteLabel j) ↔
    pillar k r∈patterns (siteClass k j) := by decide +kernel
theorem incompatible_ends : ∀ k e f s t,e≠f → ¬Disjoint (patterns (endpointLabel k e s)) (patterns (endpointLabel k f t)) := by decide +kernel

theorem single_opposite_cost (g : WindowGraph) (w : V g.Sites) (law : capacities w) (pos : ∀ i,0<w i)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    {t : Fin 6→g.Sites} {φ : g.Sites→Fin 9} (m : Classes g.rel t φ) (lab : ∀ i j,j∈near i ↔ g.rel (t i) (t j))
    (k : Fin 3) (active : RealEdge g.rel φ k) (off₁ : ¬RealEdge g.rel φ (k+1)) (off₂ : ¬RealEdge g.rel φ (k+2)) :
    beta (matrixOf g.rel) w≤23/1152 := by
  classical
  have any (i : Fin 3) : Nonempty (Fibre φ (core i)) := by
    obtain ⟨z,h⟩:=hubs_real m (exact_degree_maximal g.sym g.loopless g.tri w pos reg high) lab i;exact ⟨⟨z,h⟩⟩
  obtain ⟨q,h,b₀,b₁,loc,edge,hubs,bits⟩:=single_signatures g.sym g.tri m w law pos reg high (fun i=>Classical.choice (any i)) k active off₁ off₂
  let v : SecondOccurrence.Site→g.Sites:=Sum.elim (fun r=>t (pillar k r)) (Sum.elim (fun p=>q p.1 p.2) h)
  have tag (j : SecondOccurrence.Site) : φ (v j)=siteClass k j := by
    rcases j with r|⟨e,s⟩|z
    · exact m.rooted _
    · exact loc _ _
    · exact hubs _
  have roots r j : SecondOccurrence.rootIndex r∈SecondOccurrence.pattern (SecondOccurrence.siteLabel j) ↔ g.rel (v (.inl r)) (v j) := by
    rw [read_row,←tag];exact m.trace _ _
  have apart e f s u (diff : e≠f) : ¬g.rel (q e s) (q f u) := by
    intro hit;have dis:=m.edge _ _ hit;rw [loc,loc] at dis;exact incompatible_ends _ _ _ _ _ diff dis
  have hub i j : ¬g.rel (h i) (h j) := by
    intro hit;have dis:=m.edge _ _ hit;rw [hubs,hubs] at dis;exact distinct_patterns _ dis
  obtain ⟨tour,chart⟩:=SecondOccurrence.fill_chart g.sym g.loopless v b₀ b₁ roots edge apart hub bits
  exact ChvatalModel.Supports.induced_cost g.sym g.tri tour chart w law pos reg
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.read_row
#print axioms SparseHalfSuite.Graphon.Hexagon.incompatible_ends
#print axioms SparseHalfSuite.Graphon.Hexagon.single_opposite_cost

