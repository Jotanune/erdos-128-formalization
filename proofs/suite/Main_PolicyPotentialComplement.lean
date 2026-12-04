import Main_PolicyPotentialRead
import Main_RestorationPair
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem imbalance_identity (d : R2Replay.Data) (s : State) (x : ℕ→ℝ) (face : FaceState d.graph s x)
    (good : d.graph.valid=true) : degreePrice d x=graphCost d.graph x-graphCost d.graph (fun i=>vertexWeight d.graph i-x i) := by
  let g:=d.graph
  let w (i : Fin g.units.size):=vertexWeight g i.val
  let f (i : Fin g.units.size):=x i.val
  let A:=fullAdj g
  let M:=(d.med:ℝ)/(g.units.toList.sum:ℝ)
  obtain ⟨non,pos,sy,_⟩:=valid_full_graph g good
  have bal : (∑ i,(f i-w i/2))=0:=by
    rw [sum_sub_distrib];change (∑ i : Fin g.units.size,x i.val)-(∑ i : Fin g.units.size,vertexWeight g i.val/2)=0
    rw [face.quota,(initial_face g non pos).quota,sub_self]
  have item (i : Fin g.units.size) : (f i-w i/2)*(row A w i-M)=f i*row A w i-w i*row A w i/2-(f i-w i/2)*M:=by ring
  change (∑ i,(f i-w i/2)*(row A w i-M))=SparseHalfSuite.energy A f-SparseHalfSuite.energy A (fun i=>w i-f i)
  rw [Cuts.residual_complement_cost A sy w f,form_symm sy w f]
  simp_rw [item]
  simp only [sum_sub_distrib,div_eq_mul_inv,←sum_mul]
  simp only [sum_sub_distrib,div_eq_mul_inv,←sum_mul] at bal
  rw [bal,zero_mul,sub_zero]
  change form A f w-form A w w/2=SparseHalfSuite.energy A f-(SparseHalfSuite.energy A f+form A w w/2-form A f w)
  ring

theorem potential_complement (d : R2Replay.Data) (s : State) (x : ℕ→ℝ) (face : FaceState d.graph s x)
    (good : d.graph.valid=true) : physicalPotential d (fun i=>vertexWeight d.graph i-x i)=physicalPotential d x := by
  let w:=vertexWeight d.graph
  have flip : degreePrice d (fun i=>w i-x i)= -degreePrice d x := by
    unfold degreePrice;rw [←sum_neg_distrib];apply sum_congr rfl
    intro i _;dsimp only [w];ring
  have price:=imbalance_identity d s x face good
  change graphCost d.graph (fun i=>w i-x i)-degreePrice d (fun i=>w i-x i)/2-(degreePrice d (fun i=>w i-x i))^2/medianSpread d=_
  rw [flip,neg_sq];unfold physicalPotential;change degreePrice d x=graphCost d.graph x-graphCost d.graph (fun i=>w i-x i) at price
  linarith

theorem equal_midpoint_times (s : State) (v : Vec) (i : ℕ) (w h : ℕ→ℝ)
    (opposite : upperHit s (v.map Box.neg) i= !(upperHit s v i)) :
    rayTime s v i (fun j=>w j/2) w h=rayTime s (v.map Box.neg) i (fun j=>w j/2) w (fun j=> -h j) := by
  unfold rayTime;rw [opposite];cases upperHit s v i <;> simp <;> ring
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.imbalance_identity
#print axioms SparseHalfSuite.ReplayBounds.potential_complement
#print axioms SparseHalfSuite.ReplayBounds.equal_midpoint_times
