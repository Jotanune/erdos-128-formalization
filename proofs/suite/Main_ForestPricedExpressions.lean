import Main_ForestPricedNodes

import Main_ForestCenteredSlab

namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape

open ForestArithmetic

variable {n : ℕ} {α : Type} {d : TapeModel n α}

structure PackedObservations (d : TapeModel n α) where
  r : PricedNode d
  L : PricedNode d
  T : PricedNode d
  q : PricedNode d
  y : PricedNode d
  h : PricedNode d
  p : PricedNode d
  cap : PricedNode d

def PackedObservations.code (s : PackedObservations d):Observations n:=⟨s.r.code,s.L.code,s.T.code,s.q.code,s.y.code,s.h.code,s.p.code,s.cap.code⟩

structure PackedInput (d : TapeModel n α) where
  r : PricedNode d
  L : PricedNode d
  s : PricedNode d
  k : PricedNode d
  p : PricedNode d
  t : PricedNode d
  C : PricedNode d
  U : PricedNode d
  h : PricedNode d
  α : PricedNode d
  z₀ : PricedNode d
  z₁ : PricedNode d

def PackedInput.code (s : PackedInput d):Input n:=⟨s.r.code,s.L.code,s.s.code,s.k.code,s.p.code,s.t.code,s.C.code,s.U.code,s.h.code,s.α.code,s.z₀.code,s.z₁.code⟩

structure PackedLinear (d : TapeModel n α) where
  c : PricedNode d
  b : PricedNode d

def PackedLinear.code (s : PackedLinear d):Linear n:=⟨s.c.code,s.b.code⟩

structure PackedQuadratic (d : TapeModel n α) where
  c : PricedNode d
  b : PricedNode d
  a : PricedNode d

def PackedQuadratic.code (s : PackedQuadratic d):Quadratic n:=⟨s.c.code,s.b.code,s.a.code⟩

def PackedObservations.input (obs : PackedObservations d) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (z₀ z₁ : PricedNode d):PackedInput d:=
  let k:=4*obs.T
  let s:=(obs.r/2-k*(obs.p*obs.p))/obs.q
  let t:=((obs.T-obs.cap+(obs.y*obs.y)*(obs.r/2))/(obs.y*obs.y))/obs.q
  let C:=(obs.h*obs.L+obs.r/2-t-k*(obs.p*obs.p))/obs.p
  let intercept:=match o with
    | .residual=>(.const J:PricedNode d)-obs.r*((1/2)-obs.L)
    | .absolute=>obs.r*(.const H:PricedNode d)
  let U:=intercept-(.const w.B:PricedNode d)*(obs.r*(s-obs.r))-(.const w.K:PricedNode d)*(obs.r/2)
  ⟨obs.r,obs.L,s,k,obs.p,t,C,U,obs.h,(.const (3673/10000):PricedNode d)/obs.y,z₀,z₁⟩

theorem project_PackedObservations_input (x : PackedObservations d) (w : Multipliers) (o : ForestObservable) (J H : ℚ) (a b : PricedNode d) : (x.input w o J H a b).code=x.code.input w o J H a.code b.code:=by cases o <;> rfl

def packedCut {d : TapeModel 15 α} (fixed : Bool) : PackedObservations d:=
  ⟨.binary .mul (.const 2) (.var 5),.var 14,.var 9,.var 3,.var 12,.var 4,.var 2,
   if fixed then .var 7 else .var 13⟩

theorem project_packedCut {d : TapeModel 15 α} (f : Bool) : (packedCut (d:=d) f).code=observedCut f:=by cases f <;> rfl

def packedRaw {d : TapeModel 6 α} (ceiling : Option ℚ):PackedObservations d:=
  let x : PricedNode d:=.var 0
  let z : PricedNode d:=.var 1
  let L : PricedNode d:=.var 2
  let T : PricedNode d:=.var 3
  let y:=1-x
  let p:=1/(2*y)
  let j:=(1-z)*4*T*(.unary (.powNonnegative 2) y)+z*((.const (2/47):PricedNode d)+x*((1/2)-x)/2-T)
  let cap:PricedNode d:=match ceiling with | some c=>.const c | none=>.var 4
  ⟨2*(j/(.unary (.powNonnegative 2) y)),L,T,1-p,y,x/y,p,cap⟩

theorem project_packedRaw {d : TapeModel 6 α} (c : Option ℚ) : (packedRaw (d:=d) c).code=rawObs c:=by cases c <;> rfl

def packedIntercept (w : Multipliers) (o : ForestObservable) (high : Bool) (x : PackedInput d):PackedQuadratic d:=
  let b:PricedNode d:=.const w.B
  let k:PricedNode d:=.const w.K
  let a:PricedNode d:=.const w.a
  let e:PricedNode d:=.const w.e
  let v:PricedNode d:=.const w.N
  let u:=b*(x.s-2*x.k*x.p)+v*x.C
  let v₂:=(b+v)*x.k
  let σ : PricedNode d:=if high then 1 else -1
  ⟨-a*x.r-b*(x.r*x.r)-e*x.L+u*x.z₀-v₂*(x.z₀*x.z₀)+
      (match o with | .residual=> -x.r*x.L | .absolute=>0)-x.U,
    a+2*b*x.r-v*x.t+u*x.z₁-2*v₂*x.z₀*x.z₁+(match o with | .residual=>x.L | .absolute=> -σ)-
      (if high then k else 0),-b-v₂*(x.z₁*x.z₁)⟩

theorem project_packedIntercept (w : Multipliers) (o : ForestObservable) (high : Bool) (x : PackedInput d) : (packedIntercept w o high x).code=intercept w o high x.code:=by cases o <;> cases high <;> rfl

def packedSlope (w : Multipliers) (o : ForestObservable) (high : Bool) (x : PackedInput d):PackedLinear d:=
  let e:PricedNode d:=.const w.e
  let v:PricedNode d:=.const w.N
  let σ : PricedNode d:=if high then 1 else -1
  match o with
  | .residual=>⟨e+x.r,v*x.h-1⟩
  | .absolute=>⟨e,v*x.h+2*σ⟩

theorem project_packedSlope (w : Multipliers) (o : ForestObservable) (high : Bool) (x : PackedInput d) : (packedSlope w o high x).code=slope w o high x.code:=by cases o <;> cases high <;> rfl

def packedTail (x : PackedInput d):PackedQuadratic d:=
  ⟨x.C*x.z₀-x.k*(x.z₀*x.z₀),x.h-x.t+x.C*x.z₁-2*x.k*x.z₀*x.z₁,-x.k*(x.z₁*x.z₁)⟩

theorem project_packedTail (x : PackedInput d) : (packedTail x).code=tail x.code:=by rfl

def packedAffine (f : PackedQuadratic d) (a e : PackedLinear d):PackedQuadratic d:=
  ⟨f.c+a.c*e.c,f.b+a.c*e.b+a.b*e.c,f.a+a.b*e.b⟩

theorem project_packedAffine (f : PackedQuadratic d) (a e : PackedLinear d) : (packedAffine f a e).code=affineProduct f.code a.code e.code:=by rfl

def packedHigher (f g : PackedQuadratic d) (s : PackedLinear d) (h : PricedNode d) : Fin 4→PricedNode d:=
  ![s.c*g.c,h*f.c+s.b*g.c+s.c*g.b,h*f.b+s.b*g.b+s.c*g.a,h*f.a+s.b*g.a]

theorem project_packedHigher (f g : PackedQuadratic d) (s : PackedLinear d) (h : PricedNode d) : (fun k=>(packedHigher f g s h k).code)=higherProduct f.code g.code s.code h.code:=by funext k;fin_cases k <;> rfl

def packedSign (s : PackedLinear d) (positive : Bool):PackedQuadratic d:=
  if positive then ⟨-s.c,-s.b,.const 0⟩ else ⟨s.c,s.b,.const 0⟩

theorem project_packedSign (s : PackedLinear d) (b : Bool) : (packedSign s b).code=signPolynomial s.code b:=by cases b <;> rfl

def PackedQuadratic.coeffs (f : PackedQuadratic d) : Fin 4→PricedNode d:=![f.c,f.b,f.a,.const 0]

theorem project_PackedQuadratic_coeffs (f : PackedQuadratic d) : (fun k=>(f.coeffs k).code)=f.code.coeffs:=by funext k;fin_cases k <;> rfl

def Choice.packedEndpoint (a : Choice) (x : PackedInput d):PackedLinear d:=
  match a with
  | .capacity=>⟨x.α/x.h,-1/x.h⟩
  | .flip=>⟨0,1/x.h⟩
  | .lowerHalf | .upperHalf=>⟨1/2,0⟩
  | _=>⟨1,0⟩

theorem project_Choice_packedEndpoint (a : Choice) (x : PackedInput d) : (a.packedEndpoint x).code=a.endpoint x.code:=by cases a <;> rfl

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_PackedObservations_input

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_packedCut

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_packedRaw

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_packedIntercept

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_packedSlope

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_packedTail

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_packedAffine

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_packedHigher

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_packedSign

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_PackedQuadratic_coeffs

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.project_Choice_packedEndpoint
