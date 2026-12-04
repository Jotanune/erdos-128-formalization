import Main_PolicyProgramAccepted
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def activeReal (g : Graph) (U : Array ℕ) (i j : Fin U.size) : ℝ := if g.adj U[i.val]! U[j.val]! then 1 else 0

set_option maxHeartbeats 650000 in
/-- On a nonflat fourth-policy face, acceptance by the original interpreter
encloses the centered image of a nonzero multiple of an actual low eigenmode. -/
theorem accepted_full_mode (g : Graph) (s : State) (p : Proposal) (out : Vec×Bool)
    (good : g.valid=true) (indices : ∀ i : Fin s.active.size,s.active[i.val]!<g.units.size)
    (flat : flatActive g s=false) (accepted : direction g s 4 p=some out) :
    let a:=realWeights g s.active
    let H:=activeReal g s.active
    let deg:=image H a
    ∃ (e : V (Fin s.active.size)) (lam b : ℝ),out.2=false ∧ form (fullMass a) e e=1 ∧ lam<(p.alpha:ℝ)/scale ∧
      (∀ i,row (fullStiffness H a deg) e i=lam*row (fullMass a) e i) ∧ (fun i=>b*e i)≠0 ∧
      VecTruth out.1 (fun i=>b*e i-a i*((∑ j,b*e j)/(∑ j,a j))) := by
  let U:=s.active
  let A:=activeMatrix g U
  let w:=localWeights g U
  let D:=applied A w
  let v:=trialVector p true
  let a:=realWeights g U
  let H:=activeReal g U
  let deg:=image H a
  let F:=activeResidual A D w v p.lam true U.size
  let N:=residualBill F w U.size
  let r:=integerRadius N p.alpha p.lam
  obtain ⟨minimum,_,_,cases'⟩:=accepted_direction g s 4 p out accepted
  rcases cases' with flat'|small|spec
  · rw [flat] at flat';simp at flat'
  · exact False.elim (small.2.2.1 rfl)
  obtain ⟨_,_,pass,result⟩:=spec
  obtain ⟨mass,sy,_⟩:=valid_active_law g U good indices
  have wa : VecTruth w a := weights_truth g U indices mass
  have row : MatTruth A H := active_truth g U
  have dv : VecTruth D deg := applied_truth A H w a row wa
  have actual := fourth_mobility U s.f w D wa.1
  have data : ((((p.trial.size==U.size && p.alpha>p.lam) && (w.all fun b=>b.lo>0 && b.hi≤unitScale)) &&
      oneNegative (activePencil A w D w U.size U.size true p.alpha)) &&
      (N≥0 && rootBound N 0 1024 11*rootBound N 0 1024 11≥N) && (v.any fun b=>b.mag>r))=true := by
    let d:=activeMobility U s.f w D 4
    let amount (d : Vec):=residualBill (activeResidual A D d v p.lam true U.size) d U.size
    let passes (d : Vec) : Bool := ((((p.trial.size==U.size && p.alpha>p.lam) && (d.all fun b=>b.lo>0 && b.hi≤unitScale)) &&
      oneNegative (activePencil A w D d U.size U.size true p.alpha)) &&
      (amount d≥0 && rootBound (amount d) 0 1024 11*rootBound (amount d) 0 1024 11≥amount d)) &&
      (v.any fun b=>b.mag>integerRadius (amount d) p.alpha p.lam)
    change passes w=true
    change passes d=true at pass
    exact (show d=w from actual) ▸ pass
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at data
  obtain ⟨⟨⟨⟨⟨shape,gap⟩,mob⟩,inertia⟩,_,root⟩,survives⟩:=data
  have tx : ∃ x : V (Fin U.size),VecTruth v x := by rw [←shape];exact ⟨_,full_trial p⟩
  obtain ⟨x,xt⟩:=tx
  have bounds (i : Fin U.size) := guard_mobility w mob i.val (wa.1.symm ▸ i.isLt)
  have trials (i : Fin U.size) := point_trials p true _ (read_member v i.val (xt.1.symm ▸ i.isLt))
  obtain ⟨e,lam,b,norm,low,eig,nz,enc⟩:=full_program_mode A w D v H a deg x sy row wa dv xt
    (fun i=>(bounds i).1) (fun i=>(bounds i).2) _ _ gap inertia root trials (guard_survival v r xt.1 survives)
  have non : (sumV w).avoidZero=true := by
    apply sum_avoids_zero (by rw [wa.1];change 0<s.active.size;omega)
    intro k;exact (bounds ⟨k.val,wa.1 ▸ k.isLt⟩).1
  have read : out=(finalCentre w (v.map fun b=>widen b r) U.size,false) := by
    let getOutput (d : Vec) := (finalCentre w (v.map fun b=>widen b (integerRadius
      (residualBill (activeResidual A D d v p.lam true U.size) d U.size) p.alpha p.lam)) U.size,false)
    change out=getOutput (activeMobility U s.f w D 4) at result
    change out=getOutput w
    exact actual ▸ result
  rw [read];exact ⟨e,lam,b,rfl,norm,low,eig,nz,final_centre_data w _ a _ wa enc non⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.accepted_full_mode

