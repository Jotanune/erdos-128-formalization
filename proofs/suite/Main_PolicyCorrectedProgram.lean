import Main_PolicyTreeRead
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def correctedMatrix (g : Graph) (D : Array ℕ) (L : ℕ) (U : Array ℕ) :=
  let diff (i : ℕ):=(D[U[i]!]!:ℤ)-(D[U[U.size-1]!]!:ℤ)
  makeM U.size fun i j=>
    let a:=if g.adj U[i]! U[j]! then one else z
    if L==0 then a else a.sub (Box.ratio (2*diff i*diff j) L)

def correctedResidual (A : Mat) (w v : Vec) (t : ℤ) (n : ℕ) :=
  let Av:=applied A v
  let center:=(dots w Av).div (sumV w)
  makeV n fun i=>((SpectralReplay.get w i).mul ((SpectralReplay.get Av i).sub center)).sub ((Box.raw t).mul (SpectralReplay.get v i))

def correctedData (g : Graph) (D : Array ℕ) (L : ℕ) (U : Array ℕ) (p : Proposal) : BranchData :=
  let A:=correctedMatrix g D L U
  let w:=localWeights g U
  let v:=trialVector p false
  let F:=correctedResidual A w v p.lam U.size
  let N:=residualBill F w U.size
  ⟨U.size,U.size-1,false,A,w,#[],w,v,F,N,integerRadius N p.alpha p.lam⟩

def scalarRun (B : BranchData) (p : Proposal) : Option Vec := do
  guard (p.trial.size==B.dim && p.alpha>p.lam)
  guard (B.d.all fun a=>a.lo>0 && a.hi≤unitScale)
  guard (oneNegative (activePencil B.A B.w B.D B.d B.n B.dim false p.alpha))
  guard (B.N≥0 && rootBound B.N 0 1024 11*rootBound B.N 0 1024 11≥B.N)
  guard (B.v.any fun a=>a.mag>B.r)
  return B.v.map fun a=>widen a B.r

theorem corrected_program (data : R2Replay.Data) (D : Array ℕ) (L : ℕ) (U : Array ℕ) (p : Proposal) :
    R2Replay.dir data D L U p=(do
      guard (U.size≥2)
      let B:=correctedData data.graph D L U p
      if B.A.all (fun r=>r.all (· == z)) || U.size==2 then return pairArray U.size
      scalarRun B p) := rfl

theorem corrected_pass (data : R2Replay.Data) (D : Array ℕ) (L : ℕ) (U : Array ℕ) (p : Proposal) (out : Vec)
    (ok : R2Replay.dir data D L U p=some out) :
    let B:=correctedData data.graph D L U p
    2≤U.size ∧ ((out=pairArray U.size ∧ (B.A.all (fun r=>r.all (· == z)) || U.size==2)=true) ∨
      (B.pass p=true ∧ out=B.v.map (fun a=>widen a B.r))) := by
  let B:=correctedData data.graph D L U p
  rw [corrected_program] at ok
  have ⟨header,test⟩:=(guard_prop _ _ _).mp ok
  refine ⟨header,?_⟩
  change (if B.A.all (fun r=>r.all (· == z)) || U.size==2 then some (pairArray U.size) else scalarRun B p)=some out at test
  split at test
  · exact Or.inl ⟨(Option.some.inj test).symm,by assumption⟩
  · unfold scalarRun at test
    obtain ⟨shape,t⟩:=(checked_guard _ _ _).mp test
    obtain ⟨mass,u⟩:=(checked_guard _ _ _).mp t
    obtain ⟨inertia,v⟩:=(checked_guard _ _ _).mp u
    obtain ⟨root,w⟩:=(checked_guard _ _ _).mp v
    obtain ⟨survive,done⟩:=(checked_guard _ _ _).mp w
    refine Or.inr ⟨?_,(Option.some.inj done).symm⟩
    change (((( _ && _) && _) && _) && _)=true
    simp only [Bool.and_eq_true] at shape root ⊢
    exact ⟨⟨⟨⟨shape,mass⟩,inertia⟩,root⟩,survive⟩

theorem corrected_residual_equals (A : Mat) (w v : Vec) (t : ℤ) (n : ℕ) :
    correctedResidual A w v t n=activeResidual A #[] w v t false n := by
  have neutral (a : Box) : a.add z=a := by cases a;simp [Box.add,z,Box.whole,Box.raw]
  simp only [correctedResidual,activeResidual,Bool.false_eq_true,if_false,neutral]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.corrected_program
#print axioms SparseHalfSuite.ReplayBounds.corrected_pass
#print axioms SparseHalfSuite.ReplayBounds.corrected_residual_equals
