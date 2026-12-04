import Main_PolicyCertifiedRadius
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def activeMatrix (g : Graph) (U : Array ℕ) := makeM U.size fun i j=>if g.adj U[i]! U[j]! then one else z
def localWeights (g : Graph) (U : Array ℕ) := U.map fun i=>SpectralReplay.get g.W i
def applied (A : Mat) (v : Vec) := A.map (fun r=>dots r v)
def activeMobility (U : Array ℕ) (f w D : Vec) (m : ℕ) := makeV U.size fun j=>
  let x:=SpectralReplay.get f U[j]!
  let v:=SpectralReplay.get w j
  let a:=SpectralReplay.get D j
  if m==2 then x.mul (v.sub x)
  else if m==3 then v.mul ⟨max (Box.ratio 1 (10^10)).lo a.lo,max (Box.ratio 1 (10^10)).hi a.hi⟩ else v
def activePencil (A : Mat) (w D d : Vec) (n dim : ℕ) (full : Bool) (α : ℤ) :=
  let invD:=d.map Box.inv
  let K:=makeM dim fun i j=>
    let a:=atM A i j
    if full then if i==j then a.add ((SpectralReplay.get D i).div (SpectralReplay.get w i)) else a
    else (a.sub (atM A (n-1) j)).sub (atM A i (n-1))
  let B:=makeM dim fun i j=>(if i==j then SpectralReplay.get invD i else z).add (if full then z else SpectralReplay.get invD (n-1))
  makeM dim fun i j=>(atM K i j).sub ((Box.raw α).mul (atM B i j))
def trialVector (p : Proposal) (full : Bool) : Vec :=
  let v:=p.trial.map Box.raw
  if full then v else v.push (sumV v).neg
def activeResidual (A : Mat) (D d v : Vec) (t : ℤ) (full : Bool) (n : ℕ) :=
  let Av:=applied A v
  let c:=if full then z else (dots d Av).div (sumV d)
  makeV n fun i=>
    ((((SpectralReplay.get d i).mul ((SpectralReplay.get Av i).sub c)).add
        (if full then (SpectralReplay.get D i).mul (SpectralReplay.get v i) else z)).sub ((Box.raw t).mul (SpectralReplay.get v i)))
def finalCentre (w v : Vec) (n : ℕ) :=
  let c:=(sumV v).div (sumV w)
  makeV n fun i=>(SpectralReplay.get v i).sub ((SpectralReplay.get w i).mul c)
def detailedDirection (g : Graph) (st : State) (m : ℕ) (p : Proposal) : Option (Vec×Bool) := do
  let U:=st.active
  let n:=U.size
  guard (n≥2 && 1≤m && m≤4)
  let A:=activeMatrix g U
  if A.all (fun r=>r.all (fun v=>v==z)) then return (makeV n (fun i=>if i==0 then one else if i==1 then one.neg else z),true)
  if n==2 && m != 4 then return (#[one,one.neg],false)
  let full:=m==4
  let dim:=if full then n else n-1
  guard (p.trial.size==dim && p.alpha>p.lam)
  let w:=localWeights g U
  let D:=applied A w
  let d:=activeMobility U st.f w D m
  guard (d.all (fun a=>a.lo>0 && a.hi≤unitScale))
  guard (oneNegative (activePencil A w D d n dim full p.alpha))
  let v:=trialVector p full
  let F:=activeResidual A D d v p.lam full n
  let N:=residualBill F d n
  let root:=rootBound N 0 1024 11
  guard (N≥0 && root*root≥N)
  let err:=integerRadius N p.alpha p.lam
  guard (v.any fun a=>a.mag>err)
  let hv:=v.map fun b=>widen b err
  if full then return (finalCentre w hv n,false)
  return (hv,false)

theorem direction_program (g : Graph) (st : State) (m : ℕ) (p : Proposal) :
    direction g st m p=detailedDirection g st m p := rfl
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.direction_program

