import Main_PolicyHybridWalk
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

/-- Verify a full signless direction before projecting to the quota hyperplane. -/
def lobeBoxes (g : Graph) (U : Array ℕ) (p : Proposal) : Option Vec := do
  let A:=activeMatrix g U
  let w:=localWeights g U
  let D:=applied A w
  let v:=trialVector p true
  let N:=residualBill (activeResidual A D w v p.lam true U.size) w U.size
  let r:=integerRadius N p.alpha p.lam
  if p.trial.size=U.size ∧ p.lam<p.alpha ∧ (w.all fun b=>b.lo>0 && b.hi≤unitScale)=true ∧
      oneNegative (activePencil A w D w U.size U.size true p.alpha)=true ∧
      N≤rootBound N 0 1024 11*rootBound N 0 1024 11 ∧ (v.any fun b=>b.mag>r)=true then
    some (v.map fun b=>widen b r)
  else none

theorem lobe_mode (g : Graph) (U : Array ℕ) (p : Proposal) (out : Vec)
    (good : g.valid=true) (indices : ∀ i : Fin U.size,U[i.val]!<g.units.size)
    (ok : lobeBoxes g U p=some out) :
    let a:=realWeights g U
    let H:=activeReal g U
    let K:=fullStiffness H a (image H a)
    ∃ (e : V (Fin U.size)) (lam b : ℝ),form (fullMass a) e e=1 ∧ PSD (pencil K (fullMass a) lam) ∧
      (∀ i,row K e i=lam*row (fullMass a) e i) ∧ (fun i=>b*e i)≠0 ∧ VecTruth out (fun i=>b*e i) := by
  let A:=activeMatrix g U
  let w:=localWeights g U
  let D:=applied A w
  let v:=trialVector p true
  let a:=realWeights g U
  let H:=activeReal g U
  let deg:=image H a
  let N:=residualBill (activeResidual A D w v p.lam true U.size) w U.size
  let r:=integerRadius N p.alpha p.lam
  unfold lobeBoxes at ok
  dsimp only at ok
  split at ok
  next guards =>
    obtain ⟨shape,gap,mob,inertia,root,survives⟩:=guards
    obtain ⟨mass,sy,_⟩:=valid_active_law g U good indices
    have wa : VecTruth w a := weights_truth g U indices mass
    have rows : MatTruth A H := active_truth g U
    have dv : VecTruth D deg := applied_truth A H w a rows wa
    have tx : ∃ x : V (Fin U.size),VecTruth v x := by rw [←shape];exact ⟨_,full_trial p⟩
    obtain ⟨x,xt⟩:=tx
    have bounds (i : Fin U.size) := guard_mobility w mob i.val (wa.1.symm ▸ i.isLt)
    have trials (i : Fin U.size) := point_trials p true _ (read_member v i.val (xt.1.symm ▸ i.isLt))
    obtain ⟨e,lam,b,norm,low,eig,nz,enc⟩:=full_program_mode A w D v H a deg x sy rows wa dv xt
      (fun i=>(bounds i).1) (fun i=>(bounds i).2) _ _ gap inertia root trials (guard_survival v r xt.1 survives)
    have limits i:=mobility_bounds (wa.2 i) (bounds i).1 (bounds i).2
    have data:=full_pencil_data A w D H a deg rows wa dv (fun i=>(bounds i).1) p.alpha
    have sym:=full_forms_symmetric H sy a deg
    have coercive (u : V (Fin U.size)) (i : Fin U.size) : (u i)^2≤form (fullMass a) u u := by
      rw [full_metric];exact metric_coordinate a u (fun k=>(limits k).1) (fun k=>(limits k).2) i
    have minimal:=least_certified_mode _ _ _ sym.2 sym.1 coercive _ data.1 data.2 inertia e lam norm low eig
    exact ⟨e,lam,b,norm,minimal,eig,nz,Option.some.inj ok ▸ enc⟩
  next => contradiction
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.lobe_mode
