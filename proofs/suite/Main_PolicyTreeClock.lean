import Main_PolicyTreeRounding
import Main_PolicyPhysicalWalk
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def forkOdds (g : Graph) (s : State) (v : Vec) (i j : ℕ) :=
  let a:=R2Replay.clockAt g s v i
  let b:=R2Replay.clockAt g s (v.map Box.neg) j
  b.div (a.add b)

theorem measured_clock (g : Graph) (s t : State) (x h : ℕ→ℝ) (truth : FaceState g s x)
    (mass : g.units.toList.sum≠0) (v : Vec) (i : ℕ)
    (velocity : ∀ k : Fin s.active.size,Encloses (SpectralReplay.get v k.val) (h s.active[k.val]!))
    (ok : endpoint g s v i=some t) :
    Encloses (R2Replay.clockAt g s v i) (rayTime s v i x (vertexWeight g) h) ∧ 0<(R2Replay.clockAt g s v i).lo := by
  obtain ⟨index,nz,clock,_⟩:=passed_endpoint g s t v i ok
  let k : Fin s.active.size:=⟨indexOfSite s i,index⟩
  have lab : s.active[k.val]! = i := index_sound s i index
  have member : i∈s.active.toList := List.idxOf_lt_length_iff.mp (by simpa [indexOfSite] using index)
  have read:=velocity k
  rw [lab] at read
  have time:=endpoint_time _ _ _ (x i) (h i) (vertexWeight g i) (truth.enclosed _ (truth.indices i member))
    read (graph_weight_read g mass i (truth.indices _ member)) nz
  have clocks : R2Replay.clockAt g s v i=hitTime g s v i := by
    simp only [R2Replay.clockAt,hitTime,upperHit,hitVelocity,indexOfSite,decide_eq_true_eq]
    rfl
  rw [clocks];exact ⟨time.1,clock⟩

theorem physical_fork_odds (g : Graph) (s l r : State) (x : ℕ→ℝ) (truth : FaceState g s x)
    (mass : g.units.toList.sum≠0) (v : Vec) (d : V (Fin s.active.size)) (read : VecTruth v d)
    (i j : ℕ) (left : endpoint g s v i=some l) (right : endpoint g s (v.map Box.neg) j=some r) :
    let h:=liftDirection s.active d
    let τ:=rayTime s v i x (vertexWeight g) h
    let σ:=rayTime s (v.map Box.neg) j x (vertexWeight g) (fun k=>-h k)
    Encloses (forkOdds g s v i j) (σ/(τ+σ)) ∧ 0<τ ∧ 0<σ := by
  let U:=s.active
  let h:=liftDirection U d
  have value (k : Fin U.size) : h U[k.val]! = d k := by
    rw [getElem!_pos U k.val k.isLt];exact lift_active U truth.distinct d k
  have a:=measured_clock g s l x h truth mass v i (fun k=>by rw [value k];exact read.2 k) left
  have rev:=opposite_boxes v d read
  have b:=measured_clock g s r x (fun k=>-h k) truth mass (v.map Box.neg) j
    (fun k=>by change Encloses _ (-(h U[k.val]!));rw [value k];exact rev.2 k) right
  have pos : 0<((R2Replay.clockAt g s v i).add (R2Replay.clockAt g s (v.map Box.neg) j)).lo := add_pos a.2 b.2
  have nz : ((R2Replay.clockAt g s v i).add (R2Replay.clockAt g s (v.map Box.neg) j)).avoidZero=true := by simp [Box.avoidZero,pos]
  exact ⟨quotient b.1 (sum a.1 b.1) nz,box_positive _ a.1 a.2,box_positive _ b.1 b.2⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.measured_clock
#print axioms SparseHalfSuite.ReplayBounds.physical_fork_odds
