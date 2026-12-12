import FiniteSupport
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Finite
open Minimum PathStructure DegreeReduction Hexagon Vega Crown
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {n : ℕ}

/-- Weighted finite strict-degree implication with the finite
unweighted classification as the only external theorem. -/
theorem strict_degree (classification : StrongBT) (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (law : capacities w) (low : ∀ i,0<w i→1/3<row (matrixOf E) w i) :
    beta (matrixOf E) w ≤ 1/50:=by
  obtain ⟨G,dec,gs,gi,gt,gm,up,greater⟩:=prepare sy ir tf law
  have above (i:Live w):1/3<row (matrixOf G) (restricted w) i:=
    (low i i.property).trans_le (up i)
  have four:=strict_occurrence (live_law law) (fun i=>i.property) above
  exact greater.trans (four_bound classification gs gi gt gm (live_law law)
    (fun i=>i.property) (fun i=>(above i).le) four)

/-- At the endpoint the only remaining obstruction has a proper
three-colouring and a saturated list. -/
theorem to_three (classification : StrongBT) (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (law : capacities w) (low : ∀ i,0<w i→1/3≤row (matrixOf E) w i)
    (bad : 1/50<beta (matrixOf E) w) :
    ∃ (G : Live w→Live w→Prop) (_ : DecidableRel G),
      Symmetric G ∧ Irreflexive G ∧ TriangleFree G ∧ MaximalTF G ∧
      (∀ i,row (matrixOf G) (restricted w) i≥1/3) ∧
      1/50<beta (matrixOf G) (restricted w) ∧ ¬ FourOccurrenceProperty G ∧ ThreeColours G:=by
  classical
  obtain ⟨G,dec,gs,gi,gt,gm,up,greater⟩:=prepare sy ir tf law
  have above (i:Live w):1/3≤row (matrixOf G) (restricted w) i:=
    (low i i.property).trans (up i)
  have fail:=bad.trans_le greater
  have no : ¬FourOccurrenceProperty G:=
    fun h=>fail.not_ge (four_bound classification gs gi gt gm (live_law law)
      (fun i=>i.property) above h)
  refine ⟨G,dec,gs,gi,gt,gm,above,fail,no,?_⟩
  exact (finite_reduction gs gi gt gm (live_law law) (fun i=>i.property)
    above fail.le).resolve_left no

end
end SparseHalfSuite.Graphon.Third.Finite
#print axioms SparseHalfSuite.Graphon.Third.Finite.strict_degree
#print axioms SparseHalfSuite.Graphon.Third.Finite.to_three
#check SparseHalfSuite.Graphon.Third.Finite.strict_degree
#check SparseHalfSuite.Graphon.Third.Finite.to_three
