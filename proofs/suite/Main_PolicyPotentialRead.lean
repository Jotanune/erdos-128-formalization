import Main_PolicyMartingaleModes
import Main_PolicyGreedyWalk
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def degreeCentre (d : R2Replay.Data) (i : Fin d.graph.units.size) :=
  row (fullAdj d.graph) (fun j=>vertexWeight d.graph j.val) i-(d.med:ℝ)/(d.graph.units.toList.sum:ℝ)

def degreePrice (d : R2Replay.Data) (x : ℕ→ℝ) :=
  ∑ i : Fin d.graph.units.size,(x i.val-vertexWeight d.graph i.val/2)*degreeCentre d i

def medianSpread (d : R2Replay.Data) := ∑ i : Fin d.graph.units.size,vertexWeight d.graph i.val*|degreeCentre d i|
def physicalPotential (d : R2Replay.Data) (x : ℕ→ℝ):=graphCost d.graph x-degreePrice d x/2-(degreePrice d x)^2/medianSpread d
def spreadBox (d : R2Replay.Data):=Box.ratio (R2Replay.spread d (R2Replay.degrees d.graph)) (d.graph.units.toList.sum*d.graph.units.toList.sum:ℕ)
def CheckSpread (d : R2Replay.Data) := R2Replay.spread d (R2Replay.degrees d.graph)=0 ∨ (spreadBox d).avoidZero=true

theorem degree_price_read (data : R2Replay.Data) (s : State) (x : ℕ→ℝ) (face : FaceState data.graph s x)
    (non : data.graph.units.toList.sum≠0) :
    let g:=data.graph
    let N:=g.units.toList.sum
    let D:=R2Replay.degrees g
    let v:=makeV s.f.size (fun i=>(SpectralReplay.get s.f i).sub ((SpectralReplay.get g.W i).mul (Box.ratio 1 2)))
    Encloses (dots v (D.map fun a=>Box.ratio (Int.ofNat a-Int.ofNat data.med) N)) (degreePrice data x) := by
  intro g N D v
  have ds : D.size=g.units.size := by simp [D,R2Replay.degrees]
  have hw (i : Fin g.units.size) :=graph_weight_read g non i.val i.isLt
  have half : Encloses (Box.ratio 1 2) (1/2:ℝ):=by simpa using ratio 1 2 (by decide)
  apply vec_dot
  · refine ⟨by simp [v,makeV,face.size],?_⟩
    intro i;rw [make_coord _ _ _ (by rw [face.size];exact i.isLt)]
    simpa only [div_eq_mul_inv,one_mul] using difference (face.enclosed i.val i.isLt) (product (hw i) half)
  · refine ⟨by simpa only [Array.size_map] using ds,?_⟩
    intro i
    have hi : i.val<D.size:=ds.symm ▸ i.isLt
    rw [mapped_entry _ _ _ hi]
    have rr:=ratio (Int.ofNat D[i.val]-Int.ofNat data.med) (N:ℤ) (by exact_mod_cast non)
    simpa only [degreeCentre,actual_degree,Int.cast_sub,Int.cast_natCast,sub_div,getElem!_pos D i.val hi,D,g,N] using rr

theorem potential_read (data : R2Replay.Data) (s : State) (x : ℕ→ℝ) (face : FaceState data.graph s x)
    (good : data.graph.valid=true) (safe : CheckSpread data) :
    Encloses (R2Replay.val data (R2Replay.degrees data.graph) (R2Replay.spread data (R2Replay.degrees data.graph)) s.f)
      (physicalPotential data x) := by
  let g:=data.graph
  let N:=g.units.toList.sum
  let L:=R2Replay.spread data (R2Replay.degrees g)
  obtain ⟨non,_,sy,diag⟩:=valid_full_graph g good
  have fy:=degree_price_read data s x face non
  have en:=graph_price_sound g s.f x face.enclosed
  rw [graph_physical_price g x (fullAdj g) (fun _ _=>rfl) sy diag] at en
  have half : Encloses (Box.ratio 1 2) (1/2:ℝ):=by simpa using ratio 1 2 (by decide)
  have pay:=difference en (product fy half)
  have eq : (L:ℝ)/(N:ℝ)^2=medianSpread data:=physical_spread data
  have den : (N:ℤ)*(N:ℤ)≠0:=mul_ne_zero (by exact_mod_cast non) (by exact_mod_cast non)
  have rr:=ratio (L:ℤ) ((N:ℤ)*(N:ℤ)) den
  have rd : Encloses (spreadBox data) (medianSpread data):=by
    rw [←eq];simpa [spreadBox,L,N,Int.cast_mul,pow_two] using rr
  by_cases z : L=0
  · have zero : medianSpread data=0:=by rw [←eq,z];simp
    simpa [R2Replay.val,physicalPotential,graphCost,g,L,N,z,zero,div_eq_mul_inv] using pay
  · have guard:=(safe.resolve_left z)
    have endpay:=difference pay (quotient (product fy fy) rd guard)
    simpa [R2Replay.val,physicalPotential,spreadBox,graphCost,g,L,N,z,pow_two,div_eq_mul_inv] using endpay
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.degree_price_read
#print axioms SparseHalfSuite.ReplayBounds.potential_read
