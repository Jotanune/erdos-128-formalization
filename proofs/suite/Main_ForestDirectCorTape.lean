import Main_ForestCenteredCoordinates
import Main_ForestArithmeticForwardJet
import Main_ForestDirectTerminal
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions
abbrev Raw:=Expr 6

def compose {n m : ℕ} (f : Fin n→Expr m) : Expr n→Expr m
  | .const q=>.const q
  | .var k=>f k
  | .unary op e=>.unary op (compose f e)
  | .binary op l r=>.binary op (compose f l) (compose f r)

theorem compose_eval {n m : ℕ} (f : Fin n→Expr m) (e : Expr n) (v : Fin m→ℝ):
    (compose f e).eval v=e.eval (fun k=>(f k).eval v):=by
  induction e with
  | const _ | var _=>rfl
  | unary _ _ h=>simp only [compose,Expr.eval,h]
  | binary _ _ _ l r=>simp only [compose,Expr.eval,l,r]

/-- Every arithmetic node keeps a rectangular value enclosure. Smooth subtrees
add a Taylor enclosure, even when a minimum elsewhere is nonsmooth. -/
def enclosure (box : Fin 6→QInterval) (axes : List (Fin 6)) : Raw→Option QInterval
  | .const q=>some (.point q)
  | .var k=>some (box k)
  | .unary op e=>match (Expr.unary op e).forwardJet box axes with
    | some j=>some j.valueInterval
    | none=>do op.enclose (←enclosure box axes e)
  | .binary op e f=>match (Expr.binary op e f).forwardJet box axes with
    | some j=>some j.valueInterval
    | none=>do op.enclose (←enclosure box axes e) (←enclosure box axes f)

theorem enclosure_sound (box : Fin 6→QInterval) (axes : List (Fin 6)) (e : Raw)
    {v : Fin 6→ℝ} (inside : BoxContains box v) {a : QInterval}
    (pass : enclosure box axes e=some a) : a.Contains (e.eval v):=by
  induction e generalizing a with
  | const q=>simp only [enclosure,Option.some.injEq] at pass;exact pass ▸ QInterval.point_contains q
  | var k=>simp only [enclosure,Option.some.injEq] at pass;exact pass ▸ inside k
  | unary op e ih=>
    cases hj : (Expr.unary op e).forwardJet box axes with
    | some j=>simp only [enclosure,hj,Option.some.injEq] at pass
              exact pass ▸ ((Expr.unary op e).forwardJet_sound box axes hj).value_contains v inside
    | none=>
      cases he : enclosure box axes e with
      | none=>simp [enclosure,hj,he] at pass
      | some c=>simp only [enclosure,hj,he,Option.bind_some] at pass
                exact op.enclose_sound (ih he) pass
  | binary op l r il ir=>
    cases hj : (Expr.binary op l r).forwardJet box axes with
    | some j=>simp only [enclosure,hj,Option.some.injEq] at pass
              exact pass ▸ ((Expr.binary op l r).forwardJet_sound box axes hj).value_contains v inside
    | none=>
      cases hl : enclosure box axes l with
      | none=>simp [enclosure,hj,hl] at pass
      | some c=>
        cases hr : enclosure box axes r with
        | none=>simp [enclosure,hj,hl,hr] at pass
        | some d=>simp only [enclosure,hj,hl,hr,Option.bind_some] at pass
                  exact op.enclose_sound (il hl) (ir hr) pass

def inputBox (b : OuterRecord):Fin 6→QInterval:=
  ![⟨b.xl,b.xh⟩,⟨b.zl,b.zh⟩,⟨b.ll,b.lh⟩,⟨bandBottom,bandTop⟩,⟨b.il,b.ih⟩,⟨0,0⟩]

theorem input_fits (b : OuterRecord) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop)
    {x z i L : ℝ} (fit : InBox (coord4 x z i L) b.box):
    BoxContains (inputBox b) (DegreeTape.rawPoint T x z i L 0):=by
  intro k
  fin_cases k
  · exact fit 0
  · exact fit 1
  · exact fit 3
  · exact ⟨Rat.cast_le.mpr lo,Rat.cast_le.mpr hi⟩
  · exact fit 2
  · change ((0:ℚ):ℝ)≤0 ∧ (0:ℝ)≤((0:ℚ):ℝ);norm_num

def coords (b : OuterRecord):Fin 15→Raw:=
  let x:Raw:=.var 0
  let z:Raw:=.var 1
  let T:Raw:=.var 3
  let y:=1-x
  let yy:=Expr.unary (.powNonnegative 2) y
  let p:=1/(2*y)
  let j:=(1-z)*4*T*yy+z*((.const (2/47):Raw)+x*(1/2-x)/2-T)
  ![yy,x*y,p,1-p,x/y,j/yy,j,.const b.ih,.const (b.priceHi bandBottom),T,
    .const (b.denLo bandBottom),x,y,.var 4,.var 2]

theorem coords_exact (b : OuterRecord) {T x z i L : ℝ} (right : 3/8≤x) (level : 3/128≤T):
    (fun k=>(coords b k).eval (DegreeTape.rawPoint T x z i L 0))=entries b T x z i L:=by
  have shore:=DegreeTape.right_shore_energy right level z
  funext k
  fin_cases k <;> simp [coords,entries,prices,values,DegreeTape.rawPoint,Expr.eval,UnaryOp.eval,BinaryOp.eval,
    shore,sub_eq_add_neg,Fin.append] <;> rfl

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.compose_eval
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.enclosure_sound
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.input_fits
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.coords_exact
