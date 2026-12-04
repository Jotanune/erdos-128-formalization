import Main_PolicyHybridWalk
import Main_ForestCutTransport
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

/-- The corrected potential respects every weight-preserving automorphism,
including a swap of two equally weighted isolated-edge endpoints. -/
theorem potential_relabel (d : R2Replay.Data) (e : Fin d.graph.units.size ≃ Fin d.graph.units.size)
    (graph : ∀ i j,fullAdj d.graph (e i) (e j)=fullAdj d.graph i j)
    (weights : ∀ i,vertexWeight d.graph (e i).val=vertexWeight d.graph i.val)
    (x y : ℕ→ℝ) (read : ∀ i : Fin d.graph.units.size,y i.val=x (e i).val) :
    physicalPotential d y=physicalPotential d x := by
  let g:=d.graph
  have E : graphCost g y=graphCost g x:=by
    let f (i : Fin g.units.size):=x i.val
    have same : (fun i : Fin g.units.size=>y i.val)=f ∘ e := funext read
    have A : (fun i j=>fullAdj g (e i) (e j))=fullAdj g:=funext (fun i=>funext (graph i))
    unfold graphCost;rw [same];simpa only [A] using Cuts.relabel_energy e (fullAdj g) f
  have D (i : Fin g.units.size) : degreeCentre d (e i)=degreeCentre d i:=by
    unfold degreeCentre;congr 1
    change (∑ j,fullAdj g (e i) j*vertexWeight g j.val)=_
    rw [←e.sum_comp (fun j=>fullAdj g (e i) j*vertexWeight g j.val)]
    exact sum_congr rfl (fun j _=>by rw [graph,weights])
  have Y : degreePrice d y=degreePrice d x:=by
    unfold degreePrice
    rw [←e.sum_comp (fun i=>(x i.val-vertexWeight g i.val/2)*degreeCentre d i)]
    apply sum_congr rfl;intro i _
    rw [read,weights,D]
  unfold physicalPotential;rw [Y];change graphCost g y-_ -_=graphCost g x-_ -_;rw [E]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.potential_relabel
