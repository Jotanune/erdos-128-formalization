import Rigidity_HexagonDirected
import Rigidity_SixLevelTable
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction ColourWalk
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def band (E : I→I→Prop) (φ : I→Fin 9) (x : CoreNode φ) : Fin 6:=⟨level (arc E φ) x,(level_facts _ _).1⟩
def nodeMass (φ : I→Fin 9) (w : V I) (x : CoreNode φ):=w x.2.val

omit [Fintype I] [DecidableEq I] [DecidableRel E] in
theorem layout (sy : Symmetric E) {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ)
    (maxi : ∀ x y,x≠y → ¬E x y → ∃ z,E x z ∧ E y z)
    (short : ∀ v,¬arrives (arc E φ) 6 v) (site : CoreNode φ) :
    ∃ c : Fin 3,(∀ x : CoreNode φ,x.1=paint c (band E φ x)) ∧
      ∀ x y : CoreNode φ,E x.2.val y.2.val ↔ levelAdj (band E φ x) (band E φ y) := by
  obtain ⟨u,first⟩:=earlier_level short site (Nat.zero_le _)
  let c:=u.1
  have cmp:=core_compare sy m maxi
  have dir (x y : CoreNode φ) (h : arc E φ x y) : y.1=x.1+1:=h.1
  have colours (x : CoreNode φ) : x.1=paint c (band E φ x):=level_colour short Sigma.fst dir cmp u first x
  have oriented (x y : CoreNode φ) : arc E φ x y ↔ follows (band E φ x) (band E φ y) := by
    rw [ordered_edge short Sigma.fst dir cmp]
    rw [colours x,colours y,colour_shift]
    exact and_comm
  refine ⟨c,colours,?_⟩
  intro x y;change E x.2.val y.2.val ↔ follows _ _ ∨ follows _ _
  rw [←oriented,←oriented];constructor
  · intro edge
    rcases cyclic_or_equal x.1 y.1 with same|next|back
    · have dis:=m.edge _ _ edge;rw [x.2.property,y.2.property,same] at dis;exact False.elim (distinct_patterns _ dis)
    · exact Or.inl ⟨next,edge⟩
    · exact Or.inr ⟨back,sy edge⟩
  · rintro (e|e)
    · exact e.2
    · exact sy e.2

omit [DecidableEq I] in
theorem node_class_sum (φ : I→Fin 9) (w : V I) (k : Fin 3) : (∑ x : CoreNode φ with x.1=k,nodeMass φ w x)=push φ w (core k) := by
  rw [sum_filter,Fintype.sum_sigma];simp [nodeMass,fibre_total]

omit [DecidableEq I] in
theorem node_degree {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ) (w : V I) (x : CoreNode φ) :
    (∑ y : CoreNode φ with E x.2.val y.2.val,nodeMass φ w y)=coreDegree E φ w x.1 x.2.val := by
  rw [sum_filter,Fintype.sum_sigma]
  let f (k : Fin 3):=fibreField E φ w x.2.val (core k)
  change (∑ k,f k)=f (x.1+1)+f (x.1+2)
  have off : f x.1=0:=by
    apply fibre_miss;intro y hy edge;have dis:=m.edge _ _ edge;rw [x.2.property,hy] at dis;exact distinct_patterns _ dis
  have cyc : ∀ k : Fin 3,(∑ j,f j)=f k+f (k+1)+f (k+2) := by
    intro k;simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty];fin_cases k
    · change f 0+(f 1+(f 2+0))=f 0+f 1+f 2;ring
    · change f 0+(f 1+(f 2+0))=f 1+f 2+f 0;ring
    · change f 0+(f 1+(f 2+0))=f 2+f 0+f 1;ring
  rw [cyc x.1,off,zero_add]
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.layout
#print axioms SparseHalfSuite.Graphon.Hexagon.node_class_sum
#print axioms SparseHalfSuite.Graphon.Hexagon.node_degree

