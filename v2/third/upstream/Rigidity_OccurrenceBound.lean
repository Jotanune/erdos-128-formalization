import Rigidity_SixTable
import Rigidity_OccurrenceCensus
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

theorem six_occurrence_cost (g : WindowGraph) (w : V g.Sites) (law : capacities w) (pos : ∀ i,0<w i)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    (t : Fin 6→g.Sites) (two : ∀ x,(univ.filter (fun j=>g.rel (t j) x)).card=2) : beta (matrixOf g.rel) w≤23/1152 := by
  let E (i j : Fin 6):=g.rel (t i) (t j)
  have sy : Symmetric E:=fun _ _ h=>g.sym h
  have regE (i) : (univ.filter (E i)).card=2 := by
    rw [←two (t i)];congr 1;ext j;simp only [mem_filter,mem_univ,true_and];exact ⟨fun h=>g.sym h,fun h=>g.sym h⟩
  obtain ⟨π,r₀,r₁⟩:=SixCycle.anchored sy (fun i=>g.loopless _) (fun i j k=>g.tri (t i) (t j) (t k)) regE
  let D (i j : Fin 6):=E (π i) (π j)
  obtain ⟨a,b,c,d,e,f,eq⟩:=SixCycle.read_tail (E:=D) (fun _ _ h=>g.sym h) (fun _=>g.loopless _) r₀ r₁
  have rows (i : Fin 6) : (univ.filter (fun j=>SixCycle.tailTable a b c d e f i j=true)).card=2 := by
    have same : univ.filter (fun j=>SixCycle.tailTable a b c d e f i j=true)=univ.filter (D i) := by
      ext j;simp only [mem_filter,mem_univ,true_and];exact eq _ _
    rw [same];exact (rename_count (E (π i)) π).trans (regE _)
  obtain ⟨s,shape⟩:=SixCycle.six_comparisons a b c d e f rows
  let v:=(SixCycle.align s).trans π
  exact Hexagon.saturated_cycle_cost g w law pos reg high (t∘v)
    (fun i j=>(shape i j).trans (eq _ _))
    (fun x=>(rename_count (fun j=>g.rel (t j) x) v).trans (two x))

/-- The two incoming classification results concern only ordinary unweighted
graphs. The upper bound applies to each individual strictly positive law. -/
theorem finite_regular_cost (classification : RegulatedFourTargets) (catalogue : TwelveCensus)
    (g : WindowGraph) (w : V g.Sites) (law : capacities w) (pos : ∀ i,0<w i)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3) :
    beta (matrixOf g.rel) w≤23/1152 := by
  obtain ⟨m,hm,t,counts⟩:=finite_occurrence_witness classification g.sym g.loopless g.tri w law pos reg high
  rcases hm with rfl|rfl
  · exact six_occurrence_cost g w law pos reg high t counts
  · exact twelve_occurrence_cost catalogue g w law pos reg high t counts
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.six_occurrence_cost
#print axioms SparseHalfSuite.Graphon.finite_regular_cost
