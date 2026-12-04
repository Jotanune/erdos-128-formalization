import Main_ForestArithmeticExpressions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Symbolic partial derivatives for the certificate's smooth arithmetic.
The original interval check supplies actual positive-denominator guards.
Absolute values and minima/maxima are rejected by this smooth derivative
procedure; they require separate domain branches, not a fictitious derivative. -/

namespace SparseHalfSuite.ForestArithmetic

def coordinateLine {n : ℕ} (values : Fin n → ℝ) (axis : Fin n) (t : ℝ) : Fin n → ℝ :=
  Function.update values axis t

@[simp]
theorem Expr.eval_coordinateLine_at {n : ℕ} (e : Expr n)
    (values : Fin n → ℝ) (axis : Fin n) :
    e.eval (coordinateLine values axis (values axis)) = e.eval values := by
  simp only [coordinateLine, Function.update_eq_self]

theorem coordinateLine_contains {n : ℕ} (box : Fin n → QInterval)
    (values : Fin n → ℝ) (hv : BoxContains box values) (axis : Fin n) (t : ℝ)
    (ht : (box axis).Contains t) : BoxContains box (coordinateLine values axis t) := by
  intro v
  by_cases he : v = axis
  · subst v
    simpa only [coordinateLine, Function.update_self] using ht
  · simpa only [coordinateLine, Function.update_of_ne he] using hv v

def Expr.derivative {n : ℕ} (axis : Fin n) : Expr n → Option (Expr n)
  | .const _ => some (.const 0)
  | .var v => some (.const (if v = axis then 1 else 0))
  | .unary .neg arg => do return .unary .neg (← arg.derivative axis)
  | .unary .abs _ => none
  | .unary (.powNonnegative 0) _ => some (.const 0)
  | .unary (.powNonnegative (k + 1)) arg => do
    let da ← arg.derivative axis
    return .binary .mul (.binary .mul (.const ((k + 1 : ℕ) : ℚ)) (.unary (.powNonnegative k) arg)) da
  | .binary .add left right => do
    return .binary .add (← left.derivative axis) (← right.derivative axis)
  | .binary .mul left right => do
    let dl ← left.derivative axis
    let dr ← right.derivative axis
    return .binary .add (.binary .mul dl right) (.binary .mul left dr)
  | .binary .divPositive left right => do
    let dl ← left.derivative axis
    let dr ← right.derivative axis
    return .binary .divPositive
      (.binary .add (.binary .mul dl right) (.unary .neg (.binary .mul left dr)))
      (.unary (.powNonnegative 2) right)
  | .binary .minimum _ _ => none
  | .binary .maximum _ _ => none

/-- Successful symbolic differentiation is the actual real partial derivative
at every real point admitted by the original enclosure. It is not a derivative
sample at the rational center. -/
theorem Expr.derivative_hasDerivAt {n : ℕ} (e : Expr n) (axis : Fin n)
    (box : Fin n → QInterval) (values : Fin n → ℝ) (hv : BoxContains box values)
    {de : Expr n} {out : QInterval} (hdiff : e.derivative axis = some de)
    (henc : e.enclose box = some out) :
    HasDerivAt (fun t : ℝ => e.eval (coordinateLine values axis t))
      (de.eval values) (values axis) := by
  induction e generalizing de out with
  | const q =>
    simp only [derivative, Option.some.injEq] at hdiff
    subst de
    simpa only [eval, Rat.cast_zero] using hasDerivAt_const (values axis) (q : ℝ)
  | var v =>
    by_cases he : v = axis
    · subst v
      simp only [derivative, if_pos rfl, Option.some.injEq] at hdiff
      subst de
      simpa only [eval, if_true, Rat.cast_one, coordinateLine, Function.update_self] using
        (hasDerivAt_id' (values axis) : HasDerivAt (fun t : ℝ => t) 1 (values axis))
    · simp only [derivative, if_neg he, Option.some.injEq] at hdiff
      subst de
      simpa only [eval, Rat.cast_zero, coordinateLine, Function.update_of_ne he] using
        hasDerivAt_const (values axis) (values v)
  | unary op arg ih =>
    cases op with
    | abs => simp [derivative] at hdiff
    | neg =>
      cases hda : arg.derivative axis with
      | none => simp [derivative, hda] at hdiff
      | some da =>
        simp [derivative, hda] at hdiff
        subst de
        cases hae : arg.enclose box with
        | none => simp [enclose, hae] at henc
        | some a =>
          have ha := ih hda hae
          simpa only [eval, UnaryOp.eval] using ha.neg
    | powNonnegative k =>
      cases k with
      | zero =>
        simp only [derivative, Option.some.injEq] at hdiff
        subst de
        simpa only [eval, UnaryOp.eval, pow_zero, Rat.cast_zero] using
          hasDerivAt_const (values axis) (1 : ℝ)
      | succ k =>
        cases hda : arg.derivative axis with
        | none => simp [derivative, hda] at hdiff
        | some da =>
          simp [derivative, hda] at hdiff
          subst de
          cases hae : arg.enclose box with
          | none => simp [enclose, hae] at henc
          | some a =>
            have ha := (ih hda hae).pow (k + 1)
            simpa only [eval, UnaryOp.eval, BinaryOp.eval, eval_coordinateLine_at,
              Rat.cast_natCast, Rat.cast_add, Rat.cast_one, Nat.cast_add, Nat.cast_one,
              Nat.add_sub_cancel] using ha
  | binary op left right ihl ihr =>
    cases op with
    | minimum => simp [derivative] at hdiff
    | maximum => simp [derivative] at hdiff
    | add =>
      cases hdl : left.derivative axis with
      | none => simp [derivative, hdl] at hdiff
      | some dl =>
        cases hdr : right.derivative axis with
        | none => simp [derivative, hdl, hdr] at hdiff
        | some dr =>
          simp [derivative, hdl, hdr] at hdiff
          subst de
          cases hel : left.enclose box with
          | none => simp [enclose, hel] at henc
          | some al =>
            cases her : right.enclose box with
            | none => simp [enclose, hel, her] at henc
            | some ar =>
              have h := (ihl hdl hel).add (ihr hdr her)
              simpa only [eval, BinaryOp.eval] using h
    | mul =>
      cases hdl : left.derivative axis with
      | none => simp [derivative, hdl] at hdiff
      | some dl =>
        cases hdr : right.derivative axis with
        | none => simp [derivative, hdl, hdr] at hdiff
        | some dr =>
          simp [derivative, hdl, hdr] at hdiff
          subst de
          cases hel : left.enclose box with
          | none => simp [enclose, hel] at henc
          | some al =>
            cases her : right.enclose box with
            | none => simp [enclose, hel, her] at henc
            | some ar =>
              have h := (ihl hdl hel).mul (ihr hdr her)
              simpa only [eval, BinaryOp.eval, eval_coordinateLine_at] using h
    | divPositive =>
      cases hdl : left.derivative axis with
      | none => simp [derivative, hdl] at hdiff
      | some dl =>
        cases hdr : right.derivative axis with
        | none => simp [derivative, hdl, hdr] at hdiff
        | some dr =>
          simp [derivative, hdl, hdr] at hdiff
          subst de
          cases hel : left.enclose box with
          | none => simp [enclose, hel] at henc
          | some al =>
            cases her : right.enclose box with
            | none => simp [enclose, hel, her] at henc
            | some ar =>
              have hpos : 0 < ar.lo := by
                simp [enclose, hel, her, BinaryOp.enclose] at henc
                exact henc.1
              have hp : 0 < right.eval values :=
                (Rat.cast_pos.mpr hpos).trans_le (right.enclose_sound box values hv her).1
              have h := (ihl hdl hel).div (ihr hdr her)
                (by simpa only [eval_coordinateLine_at] using ne_of_gt hp)
              simpa only [eval, UnaryOp.eval, BinaryOp.eval, eval_coordinateLine_at,
                sub_eq_add_neg] using h

/-- The derivative enclosure is valid throughout the continuous input box. -/
theorem Expr.derivative_enclosure {n : ℕ} (e : Expr n) (axis : Fin n)
    (box : Fin n → QInterval) {de : Expr n} {valueRange derivativeRange : QInterval}
    (hdiff : e.derivative axis = some de) (hvalue : e.enclose box = some valueRange)
    (hderiv : de.enclose box = some derivativeRange)
    (values : Fin n → ℝ) (hv : BoxContains box values) :
    ∃ derivativeValue : ℝ, derivativeRange.Contains derivativeValue ∧
      HasDerivAt (fun t : ℝ => e.eval (coordinateLine values axis t))
        derivativeValue (values axis) :=
  ⟨de.eval values, de.enclose_sound box values hv hderiv,
    e.derivative_hasDerivAt axis box values hv hdiff hvalue⟩

end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.Expr.eval_coordinateLine_at
#print axioms SparseHalfSuite.ForestArithmetic.coordinateLine_contains
#print axioms SparseHalfSuite.ForestArithmetic.Expr.derivative_hasDerivAt
#print axioms SparseHalfSuite.ForestArithmetic.Expr.derivative_enclosure
