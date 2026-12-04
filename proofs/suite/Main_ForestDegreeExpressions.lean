import Main_ForestDegreePrices
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open ForestArithmetic
variable {n : ℕ}

private instance : Add (Expr n):=⟨fun a b=>.binary .add a b⟩
private instance : Sub (Expr n):=⟨fun a b=>.binary .add a (.unary .neg b)⟩
private instance : Mul (Expr n):=⟨fun a b=>.binary .mul a b⟩
private instance : Neg (Expr n):=⟨fun a=>.unary .neg a⟩
private instance : Div (Expr n):=⟨fun a b=>.binary .divPositive a b⟩
private instance (i : ℕ) : OfNat (Expr n) i:=⟨.const i⟩
@[simp] theorem eval_add (a b : Expr n) (v : Fin n→ℝ) : (a+b).eval v=a.eval v+b.eval v:=rfl
@[simp] theorem eval_sub (a b : Expr n) (v : Fin n→ℝ) : (a-b).eval v=a.eval v-b.eval v:=by change _+ -_= _;ring
@[simp] theorem eval_mul (a b : Expr n) (v : Fin n→ℝ) : (a*b).eval v=a.eval v*b.eval v:=rfl
@[simp] theorem eval_neg (a : Expr n) (v : Fin n→ℝ) : (-a).eval v= -a.eval v:=rfl
@[simp] theorem eval_div (a b : Expr n) (v : Fin n→ℝ) : (a/b).eval v=a.eval v/b.eval v:=rfl
@[simp] theorem eval_zero (v : Fin n→ℝ) : (0:Expr n).eval v=0:=by change ((0:ℚ):ℝ)=0;norm_num
@[simp] theorem eval_one (v : Fin n→ℝ) : (1:Expr n).eval v=1:=by change ((1:ℚ):ℝ)=1;norm_num
@[simp] theorem eval_two (v : Fin n→ℝ) : (2:Expr n).eval v=2:=by change ((2:ℚ):ℝ)=2;norm_num
@[simp] theorem eval_rat (q : ℚ) (v : Fin n→ℝ) : (Expr.const q).eval v=(q:ℝ):=rfl

structure Input (n : ℕ) where
  r : Expr n
  L : Expr n
  s : Expr n
  k : Expr n
  p : Expr n
  t : Expr n
  C : Expr n
  U : Expr n
  h : Expr n
  α : Expr n
  z₀ : Expr n
  z₁ : Expr n

structure Quadratic (n : ℕ) where
  c : Expr n
  b : Expr n
  a : Expr n
structure Linear (n : ℕ) where
  c : Expr n
  b : Expr n

noncomputable def Quadratic.eval (g : Quadratic n) (v : Fin n→ℝ):DegreeQuadratic:=⟨g.c.eval v,g.b.eval v,g.a.eval v⟩
noncomputable def Linear.eval (g : Linear n) (v : Fin n→ℝ):LinearPrice:=⟨g.c.eval v,g.b.eval v⟩

def intercept (w : Multipliers) (o : ForestObservable) (high : Bool) (x : Input n):Quadratic n:=
  let b:Expr n:=.const w.B
  let k:Expr n:=.const w.K
  let a:Expr n:=.const w.a
  let e:Expr n:=.const w.e
  let v:Expr n:=.const w.N
  let u:=b*(x.s-2*x.k*x.p)+v*x.C
  let v₂:=(b+v)*x.k
  let σ : Expr n:=if high then 1 else -1
  ⟨-a*x.r-b*(x.r*x.r)-e*x.L+u*x.z₀-v₂*(x.z₀*x.z₀)+
      (match o with | .residual=> -x.r*x.L | .absolute=>0)-x.U,
    a+2*b*x.r-v*x.t+u*x.z₁-2*v₂*x.z₀*x.z₁+(match o with | .residual=>x.L | .absolute=> -σ)-
      (if high then k else 0),-b-v₂*(x.z₁*x.z₁)⟩

def slope (w : Multipliers) (o : ForestObservable) (high : Bool) (x : Input n):Linear n:=
  let e:Expr n:=.const w.e
  let v:Expr n:=.const w.N
  let σ : Expr n:=if high then 1 else -1
  match o with
  | .residual=>⟨e+x.r,v*x.h-1⟩
  | .absolute=>⟨e,v*x.h+2*σ⟩

def tail (x : Input n):Quadratic n:=
  ⟨x.C*x.z₀-x.k*(x.z₀*x.z₀),x.h-x.t+x.C*x.z₁-2*x.k*x.z₀*x.z₁,-x.k*(x.z₁*x.z₁)⟩

theorem intercept_eval (w : Multipliers) (o : ForestObservable) (high : Bool) (x : Input n) (v : Fin n→ℝ) :
    (intercept w o high x).eval v=degreeIntercept w.realRow o high (x.r.eval v) (x.L.eval v)
      (x.s.eval v) (x.k.eval v) (x.p.eval v) (x.t.eval v) (x.C.eval v) (x.U.eval v) (x.z₀.eval v) (x.z₁.eval v):=by
  cases o <;> cases high <;>
    simp [intercept,Quadratic.eval,degreeIntercept,Multipliers.realRow,pow_two]

theorem slope_eval (w : Multipliers) (o : ForestObservable) (high : Bool) (x : Input n) (v : Fin n→ℝ) :
    (slope w o high x).eval v=degreeSlope w.realRow o high (x.r.eval v) (x.h.eval v):=by
  cases o <;> cases high <;> simp [slope,Linear.eval,degreeSlope,Multipliers.realRow]

theorem tail_eval (x : Input n) (v : Fin n→ℝ) :
    (tail x).eval v=tailQuadratic (x.h.eval v) (x.t.eval v) (x.C.eval v) (x.k.eval v) (x.z₀.eval v) (x.z₁.eval v):=by
  simp [tail,Quadratic.eval,tailQuadratic,pow_two]

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.intercept_eval
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.slope_eval
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.tail_eval

#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eval_add
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eval_div
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eval_mul
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eval_neg
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eval_one
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eval_rat
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eval_sub
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eval_two
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eval_zero
