import Main_PolicyProgramGuards
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def flatActive (g : Graph) (s : State) := (activeMatrix g s.active).all (fun r=>r.all (fun v=>v==z))

structure BranchData where
  n : ℕ
  dim : ℕ
  full : Bool
  A : Mat
  w : Vec
  D : Vec
  d : Vec
  v : Vec
  F : Vec
  N : ℤ
  r : ℤ

def branchData (g : Graph) (s : State) (m : ℕ) (p : Proposal) : BranchData :=
  let U:=s.active
  let n:=U.size
  let full:=m==4
  let dim:=if full then n else n-1
  let A:=activeMatrix g U
  let w:=localWeights g U
  let D:=applied A w
  let d:=activeMobility U s.f w D m
  let v:=trialVector p full
  let F:=activeResidual A D d v p.lam full n
  let N:=residualBill F d n
  ⟨n,dim,full,A,w,D,d,v,F,N,integerRadius N p.alpha p.lam⟩

def BranchData.pass (B : BranchData) (p : Proposal) :=
    (p.trial.size==B.dim && p.alpha>p.lam) &&
    (B.d.all fun a=>a.lo>0 && a.hi≤unitScale) &&
    oneNegative (activePencil B.A B.w B.D B.d B.n B.dim B.full p.alpha) &&
    (B.N≥0 && rootBound B.N 0 1024 11*rootBound B.N 0 1024 11≥B.N) &&
    (B.v.any fun a=>a.mag>B.r)

def BranchData.output (B : BranchData) :=
  let hv:=B.v.map fun v=>widen v B.r
  if B.full then finalCentre B.w hv B.n else hv

def branchRun (B : BranchData) (p : Proposal) : Option (Vec×Bool) := do
  guard (p.trial.size==B.dim && p.alpha>p.lam)
  guard (B.d.all fun a=>a.lo>0 && a.hi≤unitScale)
  guard (oneNegative (activePencil B.A B.w B.D B.d B.n B.dim B.full p.alpha))
  guard (B.N≥0 && rootBound B.N 0 1024 11*rootBound B.N 0 1024 11≥B.N)
  guard (B.v.any fun a=>a.mag>B.r)
  if B.full then return (finalCentre B.w (B.v.map fun v=>widen v B.r) B.n,false)
  return (B.v.map fun v=>widen v B.r,false)

theorem direction_branches (g : Graph) (s : State) (m : ℕ) (p : Proposal) :
    direction g s m p=(do
     guard (s.active.size≥2 && 1≤m && m≤4)
     if flatActive g s then return (makeV s.active.size (fun i=>if i==0 then one else if i==1 then one.neg else z),true)
     if s.active.size==2 && m != 4 then return (#[one,one.neg],false)
     branchRun (branchData g s m p) p) := rfl

theorem checked_guard {X : Type} (b : Bool) (x : Option X) (y : X) :
    (do guard b; x)=some y ↔ b=true ∧ x=some y := by cases b <;> simp [guard,OrElse.orElse,Alternative.failure,Option.bind]

theorem pass_and_output (B : BranchData) (p : Proposal) (out : Vec×Bool) (accept : branchRun B p=some out) :
    B.pass p=true ∧ out=(B.output,false) := by
  unfold branchRun at accept
  simp only [checked_guard] at accept
  obtain ⟨s,m,k,r,v,last⟩:=accept
  refine ⟨by simp only [BranchData.pass,s,m,k,r,v,Bool.and_self],?_⟩
  cases h : B.full <;> simpa [BranchData.output,h,eq_comm] using last
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.direction_branches
#print axioms SparseHalfSuite.ReplayBounds.checked_guard
#print axioms SparseHalfSuite.ReplayBounds.pass_and_output

