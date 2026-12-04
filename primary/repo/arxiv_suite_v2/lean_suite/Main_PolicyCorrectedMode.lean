import Main_PolicyCorrectedMatrix
import Main_PolicyLeastMode
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem corrected_spectral_mode (data : R2Replay.Data) (D : Array ℕ) (L : ℕ) (U : Array ℕ) (p : Proposal)
    (out : Vec) (good : data.graph.valid=true) (indices : ∀ i : Fin U.size,U[i.val]!<data.graph.units.size)
    (nonflat : ((correctedMatrix data.graph D L U).all (fun r=>r.all (· == z)) || U.size==2)=false)
    (ok : R2Replay.dir data D L U p=some out) :
    let a:=realWeights data.graph U
    let H:=correctedReal data.graph D L U
    ∃ (size : U.size=p.trial.size+1) (e : V (Fin p.trial.size)) (lam b : ℝ),
      form (massPencil (resizeV size a)) e e=1 ∧ lam<(p.alpha:ℝ)/scale ∧
      (∀ i,row (stiffness (resizeM size H)) e i=lam*row (massPencil (resizeV size a)) e i) ∧
      PSD (pencil (stiffness (resizeM size H)) (massPencil (resizeV size a)) lam) ∧
      (fun i=>b*anchored e i)≠0 ∧ VecTruth out (fun i=>b*anchored e i) := by
  let n:=p.trial.size
  let g:=data.graph
  let A:=correctedMatrix g D L U
  let H:=correctedReal g D L U
  let w:=localWeights g U
  let a:=realWeights g U
  let v:=trialVector p false
  let N:=residualBill (correctedResidual A w v p.lam U.size) w U.size
  obtain ⟨minimum,elem|⟨pass,output⟩⟩:=corrected_pass data D L U p out ok
  · have no : ((correctedMatrix data.graph D L U).all (fun r=>r.all (· == z)) || U.size==2)=true := elem.2
    rw [nonflat] at no;cases no
  change (((((p.trial.size==U.size-1 && p.alpha>p.lam) && (w.all fun b=>b.lo>0 && b.hi≤unitScale)) &&
    oneNegative (activePencil A w #[] w U.size (U.size-1) false p.alpha)) &&
    (N≥0 && rootBound N 0 1024 11*rootBound N 0 1024 11≥N)) && (v.any fun b=>b.mag>integerRadius N p.alpha p.lam))=true at pass
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨shape,gap⟩,mob⟩,inertia⟩,_,root⟩,survives⟩:=pass
  have size : U.size=n+1 := by dsimp [n];omega
  obtain ⟨mass,sy,diag⟩:=valid_active_law g U good indices
  have dd : VecTruth w (resizeV size a) := resize_vector size (weights_truth g U indices mass)
  have matrix : MatTruth A (resizeM size H) := resize_matrix size (corrected_entries g D L U)
  have sym : symm (resizeM size H) := fun i j=>corrected_symmetric g D L U sy _ _
  have noLoop:=corrected_last g D L U size diag
  have bounds (i : Fin (n+1)) := guard_mobility w mob i.val (dd.1.symm ▸ i.isLt)
  have tx : VecTruth v (anchored (trialCoords p)) := tangent_trial p
  have point (i : Fin (n+1)) := point_trials p false _ (read_member v i.val (tx.1.symm ▸ i.isLt))
  have okP : oneNegative (activePencil A w #[] w (n+1) n false p.alpha)=true := by
    rw [size] at inertia;exact inertia
  let N':=residualBill (activeResidual A #[] w v p.lam false (n+1)) w (n+1)
  have eq : N=N' := by dsimp only [N,N'];rw [corrected_residual_equals,size]
  have bound : N'≤rootBound N' 0 1024 11*rootBound N' 0 1024 11 := eq ▸ root
  have large : ∃ i : Fin (n+1),integerRadius N' p.alpha p.lam<(SpectralReplay.get v i.val).mag := by
    rw [←eq];exact guard_survival v _ tx.1 survives
  obtain ⟨e,lam,b,norm,low,eig,nz,enc⟩:=tangent_program_mode A w #[] w v _ _ _ sym noLoop matrix dd tx
    (fun i=>(bounds i).1) (fun i=>(bounds i).2) _ _ gap okP bound point large
  have limits i:=mobility_bounds (dd.2 i) (bounds i).1 (bounds i).2
  have enclosure:=tangent_pencil_data A w #[] w (resizeM size H) (resizeV size a) matrix dd (fun i=>(bounds i).1) p.alpha
  have forms:=anchored_forms_symmetric (resizeM size H) sym (resizeV size a)
  have minimal:=least_certified_mode _ _ _ forms.2 forms.1 (tangent_coercive _ (fun i=>(limits i).1) (fun i=>(limits i).2)) _ enclosure.1 enclosure.2 okP e lam norm low eig
  refine ⟨size,e,lam,b,norm,low,eig,minimal,nz,?_⟩
  change out=v.map (fun b=>widen b (integerRadius N p.alpha p.lam)) at output
  rw [output,eq];exact enc
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.corrected_spectral_mode
