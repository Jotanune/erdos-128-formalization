import Main_PolicyCanonicalSites
import Main_PolicyCorrectedMode
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def CorrectedChoice (data : R2Replay.Data) (U : Array ℕ) (d : V (Fin U.size)) : Prop :=
  let g:=data.graph
  let D:=R2Replay.degrees g
  let L:=R2Replay.spread data D
  let H:=correctedReal g D L U
  let w:=realWeights g U
  (((correctedMatrix g D L U).all (fun r=>r.all (· == z)) || U.size==2)=true ∧ d=pairMotion U.size) ∨
    ∃ (p : Proposal) (size : U.size=p.trial.size+1) (e : V (Fin p.trial.size)) (lam b : ℝ),
      form (massPencil (resizeV size w)) e e=1 ∧ lam<(p.alpha:ℝ)/scale ∧
      (∀ i,row (stiffness (resizeM size H)) e i=lam*row (massPencil (resizeV size w)) e i) ∧
      PSD (pencil (stiffness (resizeM size H)) (massPencil (resizeV size w)) lam) ∧
      (fun i=>b*anchored e i)≠0 ∧ d=resizeV size.symm (fun i=>b*anchored e i)

theorem stored_source (data : R2Replay.Data) (ps : List (ℕ×Proposal)) (a : Array Vec)
    (ok : R2Replay.bank data ps=some a) (i : ℕ) :
    a[i]! = (#[] : Vec) ∨ ∃ p,R2Replay.dir data (R2Replay.degrees data.graph)
      (R2Replay.spread data (R2Replay.degrees data.graph)) (maskSites data.graph i) p=some a[i]! := by
  let P (m : ℕ) (v : Vec):=v=#[] ∨ ∃ p,R2Replay.dir data (R2Replay.degrees data.graph)
    (R2Replay.spread data (R2Replay.degrees data.graph)) (maskSites data.graph m) p=some v
  exact bank_property data P (fun _=>Or.inl rfl) (fun _ p _ h=>Or.inr ⟨p,h⟩) ps a ok i

theorem physical_bank_mode (data : R2Replay.Data) (ps : List (ℕ×Proposal)) (bank : Array Vec) (U : Array ℕ)
    (can : CanonicalSites data.graph U) (indices : ∀ i : Fin U.size,U[i.val]!<data.graph.units.size)
    (good : data.graph.valid=true) (accepted : R2Replay.bank data ps=some bank)
    (used : bank[R2Replay.mask U]! ≠ #[]) :
    ∃ h : V (Fin U.size),VecTruth bank[R2Replay.mask U]! h ∧ (∑ i,h i)=0 ∧ CorrectedChoice data U h := by
  let g:=data.graph
  let D:=R2Replay.degrees g
  let L:=R2Replay.spread data D
  let v:=bank[R2Replay.mask U]!
  obtain ⟨p,read⟩:=(stored_source data ps bank accepted (R2Replay.mask U)).resolve_left used
  rw [decode_mask g U can] at read
  by_cases flat : ((correctedMatrix g D L U).all (fun r=>r.all (· == z)) || U.size==2)=true
  · have size:=(corrected_pass data D L U p v read).1
    have output : v=pairArray U.size := by
      rw [corrected_program] at read
      have step:=((guard_prop _ _ _).mp read).2
      change (if (correctedMatrix g D L U).all (fun r=>r.all (· == z)) || U.size==2 then some (pairArray U.size) else scalarRun _ p)=some v at step
      simpa only [flat,if_true,Option.some.injEq] using step.symm
    have tangent:=pair_direction size
    refine ⟨_,?_,tangent.2,Or.inl ⟨flat,rfl⟩⟩
    change VecTruth v _;rw [output];exact tangent.1
  · obtain ⟨size,e,lam,b,norm,low,eig,minimal,nz,enc⟩:=corrected_spectral_mode data D L U p v good indices (Bool.eq_false_iff.mpr flat) read
    refine ⟨_,reverse_index size enc,?_,Or.inr ⟨p,size,e,lam,b,norm,low,eig,minimal,nz,rfl⟩⟩
    rw [resize_sum,←mul_sum,anchored_zero,mul_zero]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.stored_source
#print axioms SparseHalfSuite.ReplayBounds.physical_bank_mode
