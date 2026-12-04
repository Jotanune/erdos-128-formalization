import Rigidity_HexagonBound
import Rigidity_SecondExclusive
import Rigidity_OccurrenceConnected
import Rigidity_OccurrenceTable03
import Rigidity_OccurrenceTable04
import Rigidity_OccurrenceTable05
import Rigidity_OccurrenceTable06
import Rigidity_OccurrenceTable07
import Rigidity_OccurrenceTable08
import Rigidity_OccurrenceTable09
import Rigidity_OccurrenceTable10
import Rigidity_OccurrenceTable12
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

def censusRows : Fin 12→Fin 12→Pattern12:=![FirstOccurrence.neighbours,SecondOccurrence.near,Table03.neighbours,Table04.neighbours,Table05.neighbours,Table06.neighbours,Table07.neighbours,Table08.neighbours,Table09.neighbours,Table10.neighbours,ChvatalModel.near,Table12.neighbours]

/-- Ordinary unweighted classification of connected four-regular triangle-free graphs of order twelve. -/
def TwelveCensus : Prop:=∀ (E : Fin 12→Fin 12→Prop) [DecidableRel E],Symmetric E → Irreflexive E → TriangleFree E →
  ConnectedRows E → (∀ i,(univ.filter (E i)).card=4) →
  ∃ (k : Fin 12) (π : Equiv.Perm (Fin 12)),∀ i j,j∈censusRows k i ↔ E (π i) (π j)

theorem twelve_listed_cost (g : WindowGraph) (w : V g.Sites) (law : capacities w) (pos : ∀ i,0<w i)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    (t : Fin 12→g.Sites) (k : Fin 12) (lab : ∀ i j,j∈censusRows k i ↔ g.rel (t i) (t j))
    (four : ∀ x,(univ.filter (fun j=>g.rel (t j) x)).card=4) : beta (matrixOf g.rel) w≤23/1152 := by
  have coloured (N : Fin 12→Pattern12) (F : Fin 3→Finset Pattern12) (good : ColourTableValid N F)
      (shape : ∀ i j,j∈N i ↔ g.rel (t i) (t j)) : beta (matrixOf g.rel) w≤23/1152 := by
    obtain ⟨col,proper⟩:=occurrence_colouring g.sym g.tri t N shape four F good
    exact (finite_regular_colour g w law reg high col proper).trans (by norm_num)
  fin_cases k
  · exact Hexagon.first_catalogue_cost g w law pos reg high t lab four
  · exact SecondOccurrence.saturated_second_cost g w law pos reg high t lab four
  · exact coloured _ _ Table03.verified lab
  · exact coloured _ _ Table04.verified lab
  · exact coloured _ _ Table05.verified lab
  · exact coloured _ _ Table06.verified lab
  · exact coloured _ _ Table07.verified lab
  · exact coloured _ _ Table08.verified lab
  · exact coloured _ _ Table09.verified lab
  · exact coloured _ _ Table10.verified lab
  · exact ChvatalModel.Supports.induced_cost g.sym g.tri t lab w law pos reg
  · exact coloured _ _ Table12.verified lab

theorem rename_count {I : Type} [Fintype I] (p : I→Prop) [DecidablePred p] (e : Equiv.Perm I) :
    (univ.filter (fun i=>p (e i))).card=(univ.filter p).card := by
  classical
  apply card_bij' (fun i _=>e i) (fun j _=>e.symm j)
  · intro i hi;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro j hj;apply mem_filter.mpr;exact ⟨mem_univ _,by simpa using (mem_filter.mp hj).2⟩
  · intro i _;exact e.symm_apply_apply _
  · intro j _;exact e.apply_symm_apply _

theorem twelve_occurrence_cost (catalogue : TwelveCensus) (g : WindowGraph) (w : V g.Sites)
    (law : capacities w) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf g.rel) w i=1/3)
    (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    (t : Fin 12→g.Sites) (four : ∀ x,(univ.filter (fun j=>g.rel (t j) x)).card=4) : beta (matrixOf g.rel) w≤23/1152 := by
  let E (i j : Fin 12):=g.rel (t i) (t j)
  have sy : Symmetric E:=fun _ _ h=>g.sym h
  have tf : TriangleFree E:=fun i j k=>g.tri (t i) (t j) (t k)
  have r (i : Fin 12) : (univ.filter (E i)).card=4 := by
    rw [←four (t i)];congr 1;ext j
    simp only [mem_filter,mem_univ,true_and];exact ⟨fun h=>g.sym h,fun h=>g.sym h⟩
  obtain ⟨k,π,shape⟩:=catalogue E sy (fun i=>g.loopless _) tf (occurrence_connected sy tf (by decide) (by decide) r) r
  exact twelve_listed_cost g w law pos reg high (t∘π) k shape
    (fun x=>(rename_count (fun j=>g.rel (t j) x) π).trans (four x))
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.twelve_listed_cost
#print axioms SparseHalfSuite.Graphon.rename_count
#print axioms SparseHalfSuite.Graphon.twelve_occurrence_cost
