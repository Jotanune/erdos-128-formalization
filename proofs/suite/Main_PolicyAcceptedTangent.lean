import Main_PolicyReindex
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

/-- On every nonflat face with more than two active sites the projected
direction returned for rules one to three is a nonzero lifted eigenmode
of the stiffness and mobility matrices of the actual active sites. -/
theorem accepted_tangent_mode (g : Graph) (s : State) (m : ℕ) (p : Proposal) (out : Vec×Bool)
    (position : ℕ→ℝ) (located : ∀ i : Fin s.active.size,Encloses (SpectralReplay.get s.f s.active[i.val]!) (position s.active[i.val]!))
    (good : g.valid=true) (indices : ∀ i : Fin s.active.size,s.active[i.val]!<g.units.size)
    (m4 : m≠4) (flat : flatActive g s=false) (more : s.active.size≠2) (accepted : direction g s m p=some out) :
    let a:=realWeights g s.active
    let H:=activeReal g s.active
    let μ:=mobilityLaw m (fun i : Fin s.active.size=>position s.active[i.val]!) a (image H a)
    ∃ (size : s.active.size=p.trial.size+1) (e : V (Fin p.trial.size)) (lam b : ℝ),out.2=false ∧
      form (massPencil (resizeV size μ)) e e=1 ∧ lam<(p.alpha:ℝ)/scale ∧
      (∀ i,row (stiffness (resizeM size H)) e i=lam*row (massPencil (resizeV size μ)) e i) ∧
      (fun i=>b*anchored e i)≠0 ∧ VecTruth out.1 (fun i=>b*anchored e i) := by
  let U:=s.active
  let n:=p.trial.size
  let A:=activeMatrix g U
  let w:=localWeights g U
  let D:=applied A w
  let d:=activeMobility U s.f w D m
  let v:=trialVector p false
  let a:=realWeights g U
  let H:=activeReal g U
  let deg:=image H a
  let μ:=mobilityLaw m (fun i : Fin U.size=>position U[i.val]!) a deg
  let F:=activeResidual A D d v p.lam false U.size
  let N:=residualBill F d U.size
  let r:=integerRadius N p.alpha p.lam
  have flag : (m==4)=false := by simpa using m4
  obtain ⟨minimum,pass,result⟩:=static_gate flat more accepted
  let gate (full : Bool) : Bool :=
    let dim:=if full then U.size else U.size-1
    let v':=trialVector p full
    let amount:=residualBill (activeResidual A D d v' p.lam full U.size) d U.size
    ((((p.trial.size==dim && p.alpha>p.lam) && (d.all fun b=>b.lo>0 && b.hi≤unitScale)) &&
      oneNegative (activePencil A w D d U.size dim full p.alpha)) &&
      (amount≥0 && rootBound amount 0 1024 11*rootBound amount 0 1024 11≥amount)) &&
      (v'.any fun b=>b.mag>integerRadius amount p.alpha p.lam)
  change gate (m==4)=true at pass
  rw [flag] at pass
  change (((((p.trial.size==U.size-1 && p.alpha>p.lam) && (d.all fun b=>b.lo>0 && b.hi≤unitScale)) &&
    oneNegative (activePencil A w D d U.size (U.size-1) false p.alpha)) &&
    (N≥0 && rootBound N 0 1024 11*rootBound N 0 1024 11≥N)) && (v.any fun b=>b.mag>r))=true at pass
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨shape,gap⟩,mob⟩,inertia⟩,_,root⟩,survives⟩:=pass
  have size : U.size=n+1 := by dsimp [n,U] at *;omega
  obtain ⟨mass,sy,diag⟩:=valid_active_law g U good indices
  have wa : VecTruth w a := weights_truth g U indices mass
  have rows : MatTruth A H := active_truth g U
  have dv : VecTruth D deg := applied_truth A H w a rows wa
  have dd : VecTruth d (resizeV size μ) := resize_vector size (mobility_truth U s.f w D _ a deg m located wa dv)
  have matrix : MatTruth A (resizeM size H) := resize_matrix size rows
  have isSym : symm (resizeM size H) := fun i j=>sy _ _
  have noLoop : resizeM size H (Fin.last n) (Fin.last n)=0 := by
    unfold resizeM H activeReal;rw [diag];rfl
  have bounds (i : Fin (n+1)) := guard_mobility d mob i.val (dd.1.symm ▸ i.isLt)
  have tx : VecTruth v (anchored (trialCoords p)) := tangent_trial p
  have trials (i : Fin (n+1)) := point_trials p false _ (read_member v i.val (tx.1.symm ▸ i.isLt))
  have ok : oneNegative (activePencil A w D d (n+1) n false p.alpha)=true := by
    rw [size] at inertia;exact inertia
  let N' :=residualBill (activeResidual A D d v p.lam false (n+1)) d (n+1)
  have number : N=N' := by dsimp only [N,F,N'];rw [size]
  have bound : N'≤rootBound N' 0 1024 11*rootBound N' 0 1024 11 := by rw [←number];exact root
  have large : ∃ i : Fin (n+1),integerRadius N' p.alpha p.lam<(SpectralReplay.get v i.val).mag := by
    rw [←number];exact guard_survival v r tx.1 survives
  obtain ⟨e,lam,b,norm,low,eig,nz,enc⟩:=tangent_program_mode A w D d v _ _ _ isSym noLoop matrix dd tx
    (fun i=>(bounds i).1) (fun i=>(bounds i).2) _ _ gap ok bound trials large
  let getOutput (full : Bool) :=
    let v':=trialVector p full
    let k:=integerRadius (residualBill (activeResidual A D d v' p.lam full U.size) d U.size) p.alpha p.lam
    let padded:=v'.map fun b=>widen b k
    (if full then finalCentre w padded U.size else padded,false)
  change out=getOutput (m==4) at result
  rw [flag] at result
  change out=(v.map (fun b=>widen b r),false) at result
  rw [result]
  refine ⟨size,e,lam,b,rfl,norm,low,eig,nz,?_⟩
  change VecTruth (v.map (fun b=>widen b (integerRadius N p.alpha p.lam))) _
  rw [number];exact enc
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.accepted_tangent_mode

