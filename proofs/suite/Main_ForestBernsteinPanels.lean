import Main_ForestDegreeExpressions
import Main_ForestBernsteinCached
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open ForestArithmetic
variable {n : ℕ}

inductive Method where
  | ordinary
  | cached
  | centered (axes : List (Fin n))

def Method.quad (m : Method (n:=n)) (s : Fin 4→Expr n) (b : Fin n→QInterval) (l u U : ℚ):Bool:=
  match m with
  | .cached=>cachedBernstein false s b l u U
  | .ordinary=>checkParametricQuadratic s b l u U
  | .centered axes=>checkJetParametricQuadratic s b axes l u U

def Method.cube (m : Method (n:=n)) (s : Fin 4→Expr n) (b : Fin n→QInterval) (l u U : ℚ):Bool:=
  match m with
  | .cached=>cachedBernstein true s b l u U
  | .ordinary=>checkParametricCubic s b l u U
  | .centered axes=>checkJetParametricCubic s b axes l u U

def Quadratic.coeffs (f : Quadratic n) : Fin 4→Expr n:=![f.c,f.b,f.a,.const 0]

theorem quad_sound (m : Method (n:=n)) (f : Quadratic n) (b : Fin n→QInterval) (l u U : ℚ)
    (v : Fin n→ℝ) (hv : BoxContains b v) (d : ℝ) (hd : (l:ℝ)≤d ∧ d≤(u:ℝ))
    (ok : m.quad f.coeffs b l u U=true) : (f.eval v).atDegree d≤(U:ℝ):=by
  cases m with
  | cached=>exact cached_quadratic_sound f.coeffs b v hv l u U d hd ok
  | ordinary=>exact checkParametricQuadratic_sound f.coeffs b v hv l u U d hd ok
  | centered axes=>exact checkJetParametricQuadratic_sound f.coeffs b axes l u U v hv d hd ok

def affineProduct (f : Quadratic n) (a e : Linear n):Quadratic n:=
  ⟨f.c+a.c*e.c,f.b+a.c*e.b+a.b*e.c,f.a+a.b*e.b⟩

theorem affine_eval (f : Quadratic n) (a e : Linear n) (v : Fin n→ℝ):
    (affineProduct f a e).eval v=endpointPolynomial (f.eval v) (a.eval v) (e.eval v):=rfl

def higherProduct (f g : Quadratic n) (s : Linear n) (h : Expr n) : Fin 4→Expr n:=
  ![s.c*g.c,h*f.c+s.b*g.c+s.c*g.b,h*f.b+s.b*g.b+s.c*g.a,h*f.a+s.b*g.a]

theorem higher_sound (m : Method (n:=n)) (f g : Quadratic n) (s : Linear n) (h : Expr n)
    (b : Fin n→QInterval) (l u U : ℚ) (v : Fin n→ℝ) (hv : BoxContains b v)
    (d : ℝ) (hd : (l:ℝ)≤d ∧ d≤(u:ℝ)) (ok : m.cube (higherProduct f g s h) b l u U=true) :
    cubicPurchase (f.eval v) (g.eval v) (s.eval v) (h.eval v) d≤(U:ℝ):=by
  cases m with
  | cached=>exact cached_cubic_sound _ b v hv l u U d hd ok
  | ordinary=>exact checkParametricCubic_sound _ b v hv l u U d hd ok
  | centered axes=>exact checkJetParametricCubic_sound _ b axes l u U v hv d hd ok

def signPolynomial (s : Linear n) (positive : Bool):Quadratic n:=
  if positive then ⟨-s.c,-s.b,.const 0⟩ else ⟨s.c,s.b,.const 0⟩

theorem positive_sign (s : Linear n) (v : Fin n→ℝ) (d : ℝ)
    (ok : ((signPolynomial s true).eval v).atDegree d≤0) : 0≤(s.eval v).atDegree d:=by
  simp [signPolynomial,Quadratic.eval,DegreeQuadratic.atDegree,quadraticValue] at ok
  change 0≤s.c.eval v+s.b.eval v*d;linarith only [ok]

theorem negative_sign (s : Linear n) (v : Fin n→ℝ) (d : ℝ)
    (ok : ((signPolynomial s false).eval v).atDegree d≤0) : (s.eval v).atDegree d≤0:=by
  simpa [signPolynomial,Quadratic.eval,DegreeQuadratic.atDegree,quadraticValue,Linear.eval,LinearPrice.atDegree] using ok

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.quad_sound
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.affine_eval
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.higher_sound
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.positive_sign
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.negative_sign
