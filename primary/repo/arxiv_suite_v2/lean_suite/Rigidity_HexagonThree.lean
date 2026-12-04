import Rigidity_HexagonCarrier
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction Transport
noncomputable section

/-- All three opposite pairs cannot be active in an actual finite weighted
graph of independence and regular degree one third. -/
theorem excludes_three {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (lab : ∀ i j,j∈near i ↔ E (t i) (t j))
    (w : V I) (law : capacities w) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) : ¬∀ k,RealEdge E φ k := by
  intro active
  have maxi:=exact_degree_maximal sy ir tf w pos reg high
  have chooseHub (k : Fin 3) : Nonempty (Fibre φ (core k)) := by
    obtain ⟨z,h⟩:=hubs_real m maxi lab k;exact ⟨⟨z,h⟩⟩
  let z (k : Fin 3):=Classical.choice (chooseHub k)
  have prices:=fun k=>local_prices sy tf m w pos reg high k (z k)
  choose r const facts using prices
  let p:=push φ w
  let b (i : Fin 3):=p (core i)
  have low j : b j/2≤r j:=(facts j).2.2.1 (active j)
  have constraint j : r (j+1)+r (j+2)≤b (j+1)+b (j+2)-b j:=edge_budget sy tf m w law pos reg high z r const j
  have eq:=balanced_triple b r low constraint
  let S:=carrier φ
  have hit {j : Fin 3} (v : Fibre φ (core j)) : v.val∈S := by
    apply mem_filter.mpr;rw [v.property];exact ⟨mem_univ _,(listed_core _).mpr ⟨j,rfl⟩⟩
  have deg (v : I) (inS : v∈S) : (∑ i∈S.filter (E v),w i)=value w S/2 := by
    obtain ⟨j,hj⟩:=(listed_core _).mp (mem_filter.mp inS).2
    let x : Fibre φ (core j):=⟨v,hj.symm⟩
    change (∑ i∈(carrier φ).filter (E x.val),w i)=value w (carrier φ)/2
    rw [carrier_field m w j x,core_degree m w law reg high j x,const,carrier_mass]
    obtain ⟨rj,bj⟩:=eq j
    change b j=totalCore p/3 at bj
    change totalCore p-2*b j+r j=totalCore p/2
    linarith only [bj,rj]
  have pairs := fun k=>core_pair_edge sy tf m w law pos reg high k (z k)
  obtain ⟨u,v,e⟩:=pairs 0
  exact core_cannot_be_bipartite m z pairs (E u.val) (half_regular_edges sy tf w pos S deg (hit u) (hit v) e)

theorem some_opposite_absent (g : WindowGraph) (w : V g.Sites) (law : capacities w) (pos : ∀ i,0<w i)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    (t : Fin 6→g.Sites) (lab : ∀ i j,j∈near i ↔ g.rel (t i) (t j)) (two : ∀ x,(trace g.rel t x).card=2) :
    ∃ φ,Classes g.rel t φ ∧ ∃ k,¬RealEdge g.rel φ k := by
  obtain ⟨φ,m⟩:=classes_of_cycle g.sym g.tri (exact_degree_maximal g.sym g.loopless g.tri w pos reg high) t lab two
  exact ⟨φ,m,Classical.not_forall.mp (excludes_three g.sym g.loopless g.tri m lab w law pos reg high)⟩
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.excludes_three
#print axioms SparseHalfSuite.Graphon.Hexagon.some_opposite_absent

