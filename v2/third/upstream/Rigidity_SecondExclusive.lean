import Rigidity_SecondExclusiveCharts
import Rigidity_SecondWitness
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} {E : I→I→Prop}

/-- Two adjacent exclusive vertices and one hub vertex complete an induced
Chvátal witness using ordinary occurrences, even if other indices coincide. -/
theorem exclusive_witness (sy : Symmetric E) (ir : Irreflexive E) {t : Fin 12→I} {φ : I→Fin 25}
    (m : PatternMap E t φ) (lab : ∀ i j,j∈near i ↔ E (t i) (t j))
    (k : Fin 8) {x y z : I} (hx : φ x=left k) (hy : φ y=right k) (hz : φ z=20) (edge : E x y) :
    ∃ tour : Fin 12→I,∀ i j,j∈ChvatalModel.near i ↔ E (tour i) (tour j) := by
  let v : Fin 3→I:=![x,y,z]
  let lift : ExtraSite→I:=Sum.elim t v
  have tag (a : Fin 3) : φ (v a)=extraLabel k a := by
    fin_cases a
    · exact hx
    · exact hy
    · exact hz
  have miss (a : Fin 3) : ¬E (v a) z := by intro h;have dis:=m.edge _ _ h;rw [tag,hz] at dis;exact overlaps _ _ dis
  have opposite (a b : Fin 3) : (((a==0)&&(b==1))||((a==1)&&(b==0)))=true ↔ E (v a) (v b) := by
    fin_cases a <;> fin_cases b <;> first
      | exact ⟨fun _=>edge,fun _=>rfl⟩
      | exact ⟨fun _=>sy edge,fun _=>rfl⟩
      | exact ⟨fun bad=>by contradiction,fun e=>False.elim (ir _ e)⟩
      | exact ⟨fun bad=>by contradiction,fun e=>False.elim (miss _ e)⟩
      | exact ⟨fun bad=>by contradiction,fun e=>False.elim (miss _ (sy e))⟩
  have real (i j : ExtraSite) : linked k i j=true ↔ E (lift i) (lift j) := by
    rcases i with r|a <;> rcases j with s|b
    · change decide (s∈near r)=true ↔ _
      rw [decide_eq_true_eq];exact lab r s
    · change decide (r∈pattern (extraLabel k b))=true ↔ _
      rw [←tag,decide_eq_true_eq];exact m.trace _ _
    · change decide (s∈pattern (extraLabel k a))=true ↔ _
      rw [←tag,decide_eq_true_eq];exact (m.trace _ _).trans ⟨fun e=>sy e,fun e=>sy e⟩
    · exact opposite a b
  exact ⟨fun i=>lift (exclusiveChart k i),fun i j=>((exclusive_charts k) i j).trans (real _ _)⟩

theorem saturated_second_cost (g : WindowGraph) (w : V g.Sites) (law : capacities w) (positive : ∀ x,0<w x)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    (t : Fin 12→g.Sites) (lab : ∀ i j,j∈near i ↔ g.rel (t i) (t j))
    (four : ∀ x,(univ.filter (fun j=>g.rel (t j) x)).card=4) : beta (matrixOf g.rel) w≤23/1152 := by
  classical
  have maximal:=exact_degree_maximal g.sym g.loopless g.tri w positive reg high
  obtain ⟨φ,m⟩:=make_map g.sym g.tri maximal t lab four
  by_cases none : ∀ i x y,φ x=left i → φ y=right i → ¬g.rel x y
  · exact residual_cost g w law positive reg high m lab none
  · push_neg at none;obtain ⟨k,x,y,hx,hy,edge⟩:=none
    obtain ⟨z,hz⟩:=hub_occurs m maximal lab
    obtain ⟨tour,actual⟩:=exclusive_witness g.sym g.loopless m lab k hx hy hz edge
    exact ChvatalModel.Supports.induced_cost g.sym g.tri tour actual w law positive reg
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.exclusive_witness
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.saturated_second_cost

