import Rigidity_OccurrenceBound
import Rigidity_PatternFiniteQuotient
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

theorem finite_regular_sites (classification : RegulatedFourTargets) (catalogue : TwelveCensus)
    {I : Type} [Fintype I] (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (w : V I) (law : capacities w) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) : beta (matrixOf E) w≤23/1152 := by
  classical
  have npos : 0<Fintype.card I := by
    by_contra! h
    haveI : IsEmpty I:=Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    have impossible:=law.2;simp at impossible
  let n:=Fintype.card I-1
  let e : I≃Fin (n+1):=Fintype.equivFinOfCardEq (by dsimp [n];omega)
  let g : WindowGraph:=⟨n,fun i j=>decide (E (e.symm i) (e.symm j)),
    fun _ _ h=>decide_eq_true (sy (of_decide_eq_true h)),
    fun i h=>ir _ (of_decide_eq_true h),
    fun i j k ij jk ki=>tf _ _ _ (of_decide_eq_true ij) (of_decide_eq_true jk) (of_decide_eq_true ki)⟩
  have tag (i j : I) : g.rel (e i) (e j) ↔ E i j := by simp [g,WindowGraph.rel]
  have pull (i j : I) : matrixOf E i j=matrixOf g.rel (e i) (e j):=by simp [matrixOf,tag]
  have rp (j : g.Sites) : row (matrixOf g.rel) (push e w) j=1/3 := by
    obtain ⟨i,rfl⟩:=e.surjective j
    rw [←reg i];unfold row
    simpa only [mul_comm (matrixOf g.rel _ _) _,mul_comm (matrixOf E _ _) _,←pull]
      using push_test e w (matrixOf g.rel (e i))
  have hi (S : Finset g.Sites) (ind : Independent g.rel S) : value (push e w) S≤1/3 := by
    let T:=univ.filter (fun i=>e i∈S)
    have eq : value (push e w) S=value w T:=by
      have h:=push_test e w (fun k=>if k∈S then 1 else 0)
      simpa [value,T,mul_ite,sum_filter] using h
    rw [eq];apply high;intro i hi j hj hit
    exact ind _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((tag i j).mpr hit)
  have positive (k : g.Sites) : 0<push e w k:=by
    obtain ⟨i,rfl⟩:=e.surjective k
    simpa [push,Equiv.apply_eq_iff_eq] using pos i
  exact (hom_bound e (fun i j=>(pull i j).le) law).trans
    (finite_regular_cost classification catalogue g _ (push_capacity e law) positive rp hi)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_regular_sites
