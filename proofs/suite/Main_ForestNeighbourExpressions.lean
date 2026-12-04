import Main_ForestNeighbourPrices
import Main_ForestArithmeticExpressions
namespace SparseHalfSuite.Cuts.NeighbourExpressions
open ForestArithmetic
abbrev E := Expr 11
private def c (v : ℚ) : E := .const v
private def var (i : Fin 11) : E := .var i
private def add (a b : E) : E := .binary .add a b
private def sub (a b : E) : E := .binary .add a (.unary .neg b)
private def mul (a b : E) : E := .binary .mul a b
private def divp (a b : E) : E := .binary .divPositive a b
private def mx (a b : E) : E := .binary .maximum a b
private def mn (a b : E) : E := .binary .minimum a b
def yy := var 0
def xy := var 1
def p := var 2
def q := var 3
def h := var 4
def mu := var 5
def j := var 6
def cap := var 7
def price := var 8
def T := var 9
def den := var 10
def r := mul (c 2) mu
def s := divp (sub j T) (mul yy q)
def sig := divp (sub (mul mu (sub (c 1) (mul (c 2) q))) (divp T yy)) q
def target := divp (add (sub T cap) j) (mul yy q)
def delta := sub (divp h (c 2)) target
def cutBias := divp (sub (sub price cap) (divp xy (c 2))) yy
def normalizedPrice := divp (sub price cap) yy
def coefficient := sub (mul (c 4) (sub r q)) (mx (c 0) (sub s (mul (mul (c 8) T) p)))
def rhs := mul r sig
def intercept := mul r delta
def slope := mn (divp (add (add cutBias delta) (mul s q)) p)
  (divp (sub (sub (add normalizedPrice mu) target) (mul (mul (mul (c 4) T) p) p)) p)
def degree := mx q (sub h target)
def markGap := mx (sub (.unary .neg delta) cutBias) (sub target normalizedPrice)

def lower (e : E) (b : Fin 11 → QInterval) (v : ℚ) : Bool :=
  match e.enclose b with
  | none => false
  | some a => decide (v≤a.lo)

theorem lower_sound {e : E} {b : Fin 11→QInterval} {w : Fin 11→ℝ} {v : ℚ}
    (inside : BoxContains b w) (ok : lower e b v=true) : (v:ℝ)≤e.eval w := by
  cases hc : e.enclose b with
  | none => simp [lower,hc] at ok
  | some a =>
    have hv : v≤a.lo := by simpa [lower,hc] using ok
    exact (Rat.cast_le.mpr hv).trans (e.enclose_sound b w inside hc).1

structure Budget where
  a : ℚ
  b : ℚ
  N : ℚ
  v : ℚ
  c : ℚ
  H : ℚ
  d : ℚ
  m : ℚ
  Q : ℚ
  U : ℚ
  g : ℚ
deriving Repr

def Budget.checked (w : Budget) (box : Fin 11→QInterval) : Bool :=
  lower coefficient box w.a && rhs.checkUpper box w.b && q.checkUpper box w.Q &&
  intercept.checkUpper box w.v && slope.checkUpper box w.c && lower h box w.H &&
  lower den box w.d && lower mu box w.m && degree.checkUpper box w.U && lower markGap box w.g &&
  decide ((w.Q≤w.N ∨ (0≤8*w.N+w.a ∧ w.b≤4*w.N^2+w.a*w.N)) ∧
    0<w.H ∧ 0<w.d ∧ 0≤w.U ∧ (w.v+max 0 w.c*w.N)/w.H/w.d<w.m-w.Q*w.U ∧
    w.Q*((w.v+max 0 w.c*w.N)/w.H/w.d)<w.g)

def quadraticCheck (box : Fin 11→QInterval) (a b : ℚ) : Bool :=
  lower coefficient box a && rhs.checkUpper box b && decide ((0≤a ∧ b<0) ∨ b< -(a^2)/16)

noncomputable def values (yy xy p q h μ j cap price T den : ℝ) : Fin 11→ℝ :=
  ![yy,xy,p,q,h,μ,j,cap,price,T,den]

theorem evaluations (yy' xy' p' q' h' μ' j' cap' price' T' den' : ℝ) :
    let w:=values yy' xy' p' q' h' μ' j' cap' price' T' den'
    let r':=2*μ'
    let s':=(j'-T')/(yy'*q')
    let t':=(T'-cap'+j')/(yy'*q')
    let δ:=h'/2-t'
    let cb:=(price'-cap'-xy'/2)/yy'
    let priceN:=(price'-cap')/yy'
    coefficient.eval w=4*(r'-q')-max 0 (s'-8*T'*p') ∧
    rhs.eval w=r'*((μ'*(1-2*q')-T'/yy')/q') ∧ q.eval w=q' ∧
    intercept.eval w=r'*δ ∧ slope.eval w=min ((cb+δ+s'*q')/p') ((priceN+μ'-t'-4*T'*p'*p')/p') ∧
    h.eval w=h' ∧ den.eval w=den' ∧ mu.eval w=μ' ∧ degree.eval w=max q' (h'-t') ∧
    markGap.eval w=max (-δ-cb) (t'-priceN) := by
  dsimp [values,coefficient,rhs,intercept,slope,degree,markGap,normalizedPrice,cutBias,delta,target,sig,s,r,
    yy,xy,p,q,h,mu,j,cap,price,T,den,c,var,sub,mx,mn,divp,add,mul,Expr.eval,BinaryOp.eval,UnaryOp.eval]
  simp only [sub_eq_add_neg, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, true_and, and_true]

end SparseHalfSuite.Cuts.NeighbourExpressions
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.lower_sound
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.evaluations
