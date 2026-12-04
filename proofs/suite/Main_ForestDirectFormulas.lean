import Main_ForestDirectInputs
namespace SparseHalfSuite.Cuts.DirectPanels
open ForestArithmetic
abbrev Tape:=Expr 15
private instance : Add Tape:=⟨fun a b=>.binary .add a b⟩
private instance : Sub Tape:=⟨fun a b=>.binary .add a (.unary .neg b)⟩
private instance : Mul Tape:=⟨fun a b=>.binary .mul a b⟩
private instance : Div Tape:=⟨fun a b=>.binary .divPositive a b⟩
private instance (n : ℕ) : OfNat Tape n:=⟨.const n⟩
def emin (a b : Tape):Tape:=.binary .minimum a b
def emax (a b : Tape):Tape:=.binary .maximum a b
def yyE : Tape:=.var 0
def xyE : Tape:=.var 1
def pE : Tape:=.var 2
def qE : Tape:=.var 3
def hE : Tape:=.var 4
def muE : Tape:=.var 5
def jE : Tape:=.var 6
def capE : Tape:=.var 7
def peakE : Tape:=.var 8
def tE : Tape:=.var 9
def xE : Tape:=.var 11
def yE : Tape:=.var 12
def costE : Tape:=.var 13
def densityE : Tape:=.var 14
def rE:=2*muE
def sE:=(jE-tE)/(yyE*qE)
def sigmaE:=emin ((jE*(1-2*qE)-tE)/(yyE*qE)) ((muE*(1-2*qE)-tE/yyE)/qE)
def priceE:=(tE-capE+jE)/(yyE*qE)
def deltaE:=hE/2-priceE
def slopeE:=emin ((hE*densityE+(jE-tE)/yyE-priceE)/pE) (((peakE-capE)/yyE+muE-priceE-4*tE*pE*pE)/pE)
def directionE:=4*(rE-qE)-(sE-8*tE*pE)
def allowanceE:=rE*sigmaE
def leftE:=emax 0 (qE-rE)
def rightE (degree : ℚ):=qE*emax 0 (1-rE/(.const degree))
def meanE:=rE*deltaE
def positiveE:=muE*emax 0 deltaE
def restE:=emax (1-(.const (3673/10000):Tape)/yE) (muE/sE)
def insideE:=costE-jE
def degreeE:=(.const (3673/20000):Tape)/yE
def degreeCostE:=xE*(.const (3673/20000):Tape)
def crossE (minimum : ℚ):=emin (xyE*densityE) (peakE-(.const minimum))
def biasPriceE:=emax 0 (peakE-4*tE)

def floorCheck (e : Tape) (b : Fin 15→QInterval) (v : ℚ) : Bool:=
  match e.enclose b with
  | none=>false
  | some a=>decide (v≤a.lo)

theorem floorCheck_sound {e : Tape} {box : Fin 15→QInterval} {u : Fin 15→ℝ} {a : ℚ}
    (inside : BoxContains box u) (ok : floorCheck e box a=true) : (a:ℝ)≤e.eval u:=by
  cases h : e.enclose box with
  | none=>simp [floorCheck,h] at ok
  | some b=>
    have h' : a≤b.lo:=by simpa [floorCheck,h] using ok
    exact (Rat.cast_le.mpr h').trans (e.enclose_sound box u inside h).1

@[simp] theorem tape_add (a b : Tape) (u : Fin 15→ℝ) : (a+b).eval u=a.eval u+b.eval u:=rfl
@[simp] theorem tape_sub (a b : Tape) (u : Fin 15→ℝ) : (a-b).eval u=a.eval u-b.eval u:=by change _+-_= _-_;ring
@[simp] theorem tape_mul (a b : Tape) (u : Fin 15→ℝ) : (a*b).eval u=a.eval u*b.eval u:=rfl
@[simp] theorem tape_div (a b : Tape) (u : Fin 15→ℝ) : (a/b).eval u=a.eval u/b.eval u:=rfl
@[simp] theorem tape_min (a b : Tape) (u : Fin 15→ℝ) : (emin a b).eval u=min (a.eval u) (b.eval u):=rfl
@[simp] theorem tape_max (a b : Tape) (u : Fin 15→ℝ) : (emax a b).eval u=max (a.eval u) (b.eval u):=rfl
@[simp] theorem tape_nat (n : ℕ) (u : Fin 15→ℝ) : (OfNat.ofNat n : Tape).eval u=(n:ℝ):=by change ((n:ℚ):ℝ)=_;norm_cast
@[simp] theorem tape_const (r : ℚ) (u : Fin 15→ℝ) : (Expr.const r : Tape).eval u=(r:ℝ):=rfl

@[simp] theorem eval0 (u : Fin 15→ℝ) : (0:Tape).eval u=(0:ℝ):=by exact_mod_cast tape_nat 0 u
@[simp] theorem eval1 (u : Fin 15→ℝ) : (1:Tape).eval u=(1:ℝ):=by exact_mod_cast tape_nat 1 u
@[simp] theorem eval2 (u : Fin 15→ℝ) : (2:Tape).eval u=(2:ℝ):=by exact_mod_cast tape_nat 2 u
@[simp] theorem eval4 (u : Fin 15→ℝ) : (4:Tape).eval u=(4:ℝ):=by exact_mod_cast tape_nat 4 u
@[simp] theorem eval8 (u : Fin 15→ℝ) : (8:Tape).eval u=(8:ℝ):=by exact_mod_cast tape_nat 8 u
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval0
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval1
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval2
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval4
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval8
#print axioms SparseHalfSuite.Cuts.DirectPanels.floorCheck_sound
#print axioms SparseHalfSuite.Cuts.DirectPanels.tape_add
#print axioms SparseHalfSuite.Cuts.DirectPanels.tape_sub
#print axioms SparseHalfSuite.Cuts.DirectPanels.tape_mul
#print axioms SparseHalfSuite.Cuts.DirectPanels.tape_div
#print axioms SparseHalfSuite.Cuts.DirectPanels.tape_min
#print axioms SparseHalfSuite.Cuts.DirectPanels.tape_max
#print axioms SparseHalfSuite.Cuts.DirectPanels.tape_nat
#print axioms SparseHalfSuite.Cuts.DirectPanels.tape_const
