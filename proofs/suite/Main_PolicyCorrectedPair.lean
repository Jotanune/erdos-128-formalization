import Main_PolicyPotentialComplement
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def directionAt (d : R2Replay.Data) (s : State) (p : Proposal) :=
  R2Replay.dir d (R2Replay.degrees d.graph) (R2Replay.spread d (R2Replay.degrees d.graph)) s.active p

theorem corrected_motion (d : R2Replay.Data) (s : State) (p : Proposal) (out : Vec) (x : ℕ→ℝ)
    (face : FaceState d.graph s x) (good : d.graph.valid=true) (ok : directionAt d s p=some out) :
    ∃ h : V (Fin s.active.size),VecTruth out h ∧ (∑ i,h i)=0 ∧ CorrectedChoice d s.active h := by
  let D:=R2Replay.degrees d.graph
  let L:=R2Replay.spread d D
  let U:=s.active
  have move : R2Replay.dir d D L U p=some out:=ok
  obtain ⟨len,branch⟩:=corrected_pass d D L U p out move
  have ids (i : Fin U.size) : U[i.val]!<d.graph.units.size := by
    apply face.indices
    rw [getElem!_pos U i.val i.isLt];exact List.getElem_mem (l:=U.toList) (by exact i.isLt)
  by_cases flat : ((correctedMatrix d.graph D L U).all (fun r=>r.all (· == z)) || U.size==2)=true
  · have eq : out=pairArray U.size := by
      rw [corrected_program] at move
      have step:=((guard_prop _ _ _).mp move).2
      change (if (correctedMatrix d.graph D L U).all (fun r=>r.all (· == z)) || U.size==2 then some (pairArray U.size) else scalarRun _ p)=some out at step
      simpa only [flat,if_true,Option.some.injEq] using step.symm
    obtain ⟨truth,tangent⟩:=pair_direction len
    exact ⟨_,eq ▸ truth,tangent,Or.inl ⟨flat,rfl⟩⟩
  · obtain ⟨size,e,lam,b,norm,low,eig,minimal,nz,enc⟩:=corrected_spectral_mode d D L U p out good ids (Bool.eq_false_iff.mpr flat) move
    refine ⟨_,reverse_index size enc,?_,Or.inr ⟨p,size,e,lam,b,norm,low,eig,minimal,nz,rfl⟩⟩
    rw [resize_sum,←mul_sum,anchored_zero,mul_zero]

def priceBox (d : R2Replay.Data) (s : State):=R2Replay.val d (R2Replay.degrees d.graph) (R2Replay.spread d (R2Replay.degrees d.graph)) s.f

theorem strict_corrected_child (d : R2Replay.Data) (s t : State) (x y : ℕ→ℝ)
    (sx : FaceState d.graph s x) (ty : FaceState d.graph t y) (good : d.graph.valid=true) (safe : CheckSpread d)
    (cheaper : (priceBox d s).hi<(priceBox d t).lo) : physicalPotential d x<physicalPotential d y := by
  apply (mul_lt_mul_right scale_pos).mp
  exact (potential_read d s x sx good safe).2.trans_lt
    ((show ((priceBox d s).hi:ℝ)<(priceBox d t).lo by exact_mod_cast cheaper).trans_le (potential_read d t y ty good safe).1)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.corrected_motion
#print axioms SparseHalfSuite.ReplayBounds.strict_corrected_child
