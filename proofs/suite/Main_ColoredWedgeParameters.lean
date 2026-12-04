import Main_ColoredClippedCoordinates
import Main_ColoredWedgeBoxes
namespace SparseHalfSuite.ColoredCuts.Wedge
open ForestArithmetic Cuts
abbrev E:=Expr 4
private def c (q:ℚ):E:=.const q
private def add (a b:E):E:=.binary .add a b
private def sub (a b:E):E:=.binary .add a (.unary .neg b)
private def mul (a b:E):E:=.binary .mul a b
private def divp (a b:E):E:=.binary .divPositive a b
private def sq (a:E):E:=.unary (.powNonnegative 2) a
private def x:E:=.var 0
private def j:E:=.var 1
private def i:E:=.var 2
private def L:E:=.var 3
private def T:=c (489/20000)
private def y:=sub (c 1) x
private def yy:=sq y
private def q:=sub (c 1) (divp (c (1/2)) y)
private def h:=divp x y
private def B:=divp T yy
private def μ:=divp j yy
private def s:=divp (sub j T) (mul yy q)
private def t:=divp (add (sub T i) j) (mul yy q)
private def δ:=sub t (mul h L)
private def D:=divp (c ((919/2500)/2)) y
private def cW:=divp (c 1) (mul x yy)
private def eZero:=divp (sub (mul (sub (c 1) L) δ) (mul h (sq L))) q
private def eWeight:=divp (divp h q) (mul y (sq x))
private def kFloor:=Expr.binary .maximum (c 0) (.binary .minimum (sub μ (mul D q)) (divp δ q))

structure Budget where
  ql : ℚ
  qh : ℚ
  bl : ℚ
  sh : ℚ
  mh : ℚ
  coeff : ℚ
  offset : ℚ
  weight : ℚ
  floor : ℚ

private def lower (e:E) (b:Fin 4→QInterval) (v:ℚ):Bool:=(Expr.unary .neg e).checkUpper b (-v)
def Budget.check (p : Budget) (r : CutPrices):Bool:=
  let b:=wedgeBox r
  decide (0≤p.ql ∧ 0<p.bl ∧ 0<p.sh) && lower q b p.ql && q.checkUpper b p.qh &&
    lower B b p.bl && s.checkUpper b p.sh && μ.checkUpper b p.mh && lower cW b p.coeff &&
    lower eZero b p.offset && lower eWeight b p.weight && lower kFloor b p.floor

theorem floor_sound (e:E) (b:Fin 4→QInterval) (v : Fin 4→ℝ) (fit : BoxContains b v)
    {a : ℚ} (pass : lower e b a=true): (a:ℝ)≤e.eval v:=by
  have hh:=(Expr.unary .neg e).checkUpper_sound b v fit (-a) pass
  change -e.eval v≤((-a:ℚ):ℝ) at hh
  rw [Rat.cast_neg] at hh
  exact le_of_neg_le_neg hh

theorem Budget.physical (p : Budget) (r : CutPrices) (ok : r.check=true) (pass : p.check r=true)
    {x₀ z i₀ L₀ : ℝ} (dom : PriceDomain r.region x₀ z i₀ L₀):
    let y₀:=1-x₀
    let j₀:=shoreJ coloredThreshold x₀ z
    let μ₀:=j₀/y₀^2
    let q₀:=1-(1/2)/y₀
    let s₀:=(j₀-489/20000)/(y₀^2*q₀)
    let δ₀:=(489/20000-i₀+j₀)/(y₀^2*q₀)-x₀/y₀*L₀
    0≤(p.ql:ℝ) ∧ (p.ql:ℝ)≤q₀ ∧ q₀≤(p.qh:ℝ) ∧ 0<(p.bl:ℝ) ∧ (p.bl:ℝ)≤ (489/20000)/y₀^2 ∧
    s₀≤(p.sh:ℝ) ∧ μ₀≤(p.mh:ℝ) ∧ (p.coeff:ℝ)≤1/(x₀*y₀^2) ∧
    (p.offset:ℝ)≤((1-L₀)*δ₀-x₀/y₀*L₀^2)/q₀ ∧ (p.weight:ℝ)≤(x₀/y₀)/q₀/(y₀*x₀^2) ∧
    (p.floor:ℝ)≤max 0 (min (μ₀-((919/2500)/2/y₀)*q₀) (δ₀/q₀)) ∧ 0<(p.sh:ℝ):=by
  intro y₀ j₀ μ₀ q₀ s₀ δ₀
  simp only [Budget.check,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nz,bl,sh⟩,ql⟩,qh⟩,b0⟩,sp⟩,m⟩,c0⟩,e0⟩,e1⟩,k0⟩:=pass
  have hv:=wedge_box_contains r ok dom
  let v : Fin 4→ℝ:=![x₀,j₀,i₀,L₀]
  have low (f:E) (a:ℚ) (ok : lower f (wedgeBox r) a=true): (a:ℝ)≤f.eval v:=floor_sound f _ v hv ok
  have high (f:E) (a:ℚ) (ok : f.checkUpper (wedgeBox r) a=true): f.eval v≤(a:ℝ):=f.checkUpper_sound _ v hv _ ok
  exact ⟨Rat.cast_nonneg.mpr nz,by simpa [q,y,x,v,q₀,y₀,sub,divp,c,Expr.eval,UnaryOp.eval,BinaryOp.eval,sub_eq_add_neg] using low q _ ql,
    by simpa [q,y,x,v,q₀,y₀,sub,divp,c,Expr.eval,UnaryOp.eval,BinaryOp.eval,sub_eq_add_neg] using high q _ qh,Rat.cast_pos.mpr bl,
    by simpa [B,T,yy,y,x,v,y₀,sq,sub,divp,c,Expr.eval,UnaryOp.eval,BinaryOp.eval,sub_eq_add_neg] using low B _ b0,
    by simpa [s,T,q,j,yy,y,x,v,s₀,q₀,y₀,mul,sq,sub,divp,c,Expr.eval,UnaryOp.eval,BinaryOp.eval,sub_eq_add_neg] using high s _ sp,
    by simpa [μ,j,yy,y,x,v,μ₀,y₀,sq,sub,divp,c,Expr.eval,UnaryOp.eval,BinaryOp.eval,sub_eq_add_neg] using high μ _ m,
    by simpa [cW,yy,y,x,v,y₀,mul,sq,sub,divp,c,Expr.eval,UnaryOp.eval,BinaryOp.eval,sub_eq_add_neg] using low cW _ c0,
    by simpa [eZero,δ,t,h,T,q,j,i,L,yy,y,x,v,δ₀,q₀,y₀,add,mul,sq,sub,divp,c,Expr.eval,UnaryOp.eval,BinaryOp.eval,sub_eq_add_neg] using low eZero _ e0,
    by simpa [eWeight,h,q,yy,y,x,v,q₀,y₀,mul,sq,sub,divp,c,Expr.eval,UnaryOp.eval,BinaryOp.eval,sub_eq_add_neg] using low eWeight _ e1,
    by simpa [kFloor,D,μ,δ,t,h,T,q,j,i,L,yy,y,x,v,μ₀,δ₀,q₀,y₀,add,mul,sq,sub,divp,c,Expr.eval,UnaryOp.eval,BinaryOp.eval,sub_eq_add_neg] using low kFloor _ k0,Rat.cast_pos.mpr sh⟩

end SparseHalfSuite.ColoredCuts.Wedge
#print axioms SparseHalfSuite.ColoredCuts.Wedge.floor_sound
#print axioms SparseHalfSuite.ColoredCuts.Wedge.Budget.physical
