import Main_ForestArithmeticIntervals

/-! A checked expression interpreter for rational certificates. Data are
computable; the soundness theorem quantifies over arbitrary real valuations.
Unsupported positive-denominator and nonnegative-power guards return `none`,
so rejection cannot be interpreted as a proof. -/

namespace SparseHalfSuite.ForestArithmetic

inductive UnaryOp where
  | neg
  | abs
  | powNonnegative (n : ℕ)
  deriving DecidableEq, Repr

inductive BinaryOp where
  | add
  | mul
  | divPositive
  | minimum
  | maximum
  deriving DecidableEq, Repr

def UnaryOp.enclose : UnaryOp → QInterval → Option QInterval
  | .neg, a => some a.neg
  | .abs, a => some a.absBound
  | .powNonnegative n, a => if 0 ≤ a.lo then some (a.powNonnegative n) else none

def BinaryOp.enclose : BinaryOp → QInterval → QInterval → Option QInterval
  | .add, a, b => some (a.add b)
  | .mul, a, b => some (a.mul b)
  | .divPositive, a, b => if 0 < b.lo then some (a.mul b.invPositive) else none
  | .minimum, a, b => some (a.minimum b)
  | .maximum, a, b => some (a.maximum b)

noncomputable def UnaryOp.eval : UnaryOp → ℝ → ℝ
  | .neg, x => -x
  | .abs, x => |x|
  | .powNonnegative n, x => x ^ n

noncomputable def BinaryOp.eval : BinaryOp → ℝ → ℝ → ℝ
  | .add, x, y => x + y
  | .mul, x, y => x * y
  | .divPositive, x, y => x / y
  | .minimum, x, y => min x y
  | .maximum, x, y => max x y

theorem UnaryOp.enclose_sound (op : UnaryOp) {a c : QInterval} {x : ℝ}
    (hx : a.Contains x) (h : op.enclose a = some c) : c.Contains (op.eval x) := by
  cases op with
  | neg =>
    simp only [enclose, Option.some.injEq] at h
    subst c
    exact QInterval.neg_contains hx
  | abs =>
    simp only [enclose, Option.some.injEq] at h
    subst c
    exact QInterval.absBound_contains hx
  | powNonnegative n =>
    simp only [enclose] at h
    split_ifs at h with hpos
    · cases h
      exact QInterval.powNonnegative_contains hx hpos n

theorem BinaryOp.enclose_sound (op : BinaryOp) {a b c : QInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) (h : op.enclose a b = some c) :
    c.Contains (op.eval x y) := by
  cases op with
  | add =>
    simp only [enclose, Option.some.injEq] at h
    subst c
    exact QInterval.add_contains hx hy
  | mul =>
    simp only [enclose, Option.some.injEq] at h
    subst c
    exact QInterval.mul_contains hx hy
  | divPositive =>
    simp only [enclose] at h
    split_ifs at h with hpos
    · cases h
      simpa only [eval, div_eq_mul_inv] using
        QInterval.mul_contains hx (QInterval.invPositive_contains hy hpos)
  | minimum =>
    simp only [enclose, Option.some.injEq] at h
    subst c
    exact QInterval.minimum_contains hx hy
  | maximum =>
    simp only [enclose, Option.some.injEq] at h
    subst c
    exact QInterval.maximum_contains hx hy

inductive Expr (n : ℕ) where
  | const (q : ℚ)
  | var (v : Fin n)
  | unary (op : UnaryOp) (arg : Expr n)
  | binary (op : BinaryOp) (left right : Expr n)
  deriving Repr

def Expr.enclose {n : ℕ} : Expr n → (Fin n → QInterval) → Option QInterval
  | .const q, _ => some (QInterval.point q)
  | .var v, box => some (box v)
  | .unary op arg, box => do op.enclose (← arg.enclose box)
  | .binary op left right, box => do op.enclose (← left.enclose box) (← right.enclose box)

noncomputable def Expr.eval {n : ℕ} : Expr n → (Fin n → ℝ) → ℝ
  | .const q, _ => q
  | .var v, values => values v
  | .unary op arg, values => op.eval (arg.eval values)
  | .binary op left right, values => op.eval (left.eval values) (right.eval values)

def BoxContains {n : ℕ} (box : Fin n → QInterval) (values : Fin n → ℝ) : Prop :=
  ∀ v, (box v).Contains (values v)

/-- The computable checker is sound for every real point of the input box,
not merely rational samples or the midpoint used in certificate discovery. -/
theorem Expr.enclose_sound {n : ℕ} (e : Expr n) (box : Fin n → QInterval)
    (values : Fin n → ℝ) (hv : BoxContains box values) {c : QInterval}
    (h : e.enclose box = some c) : c.Contains (e.eval values) := by
  induction e generalizing c with
  | const q =>
    simp only [enclose, Option.some.injEq] at h
    subst c
    exact QInterval.point_contains q
  | var v =>
    simp only [enclose, Option.some.injEq] at h
    subst c
    exact hv v
  | unary op arg ih =>
    cases ha : arg.enclose box with
    | none => simp [enclose, ha] at h
    | some a =>
      simp only [enclose, ha, Option.bind_some] at h
      exact op.enclose_sound (ih ha) h
  | binary op left right ihl ihr =>
    cases hl : left.enclose box with
    | none => simp [enclose, hl] at h
    | some a =>
      cases hr : right.enclose box with
      | none => simp [enclose, hl, hr] at h
      | some b =>
        simp only [enclose, hl, hr, Option.bind_some] at h
        exact op.enclose_sound (ihl hl) (ihr hr) h

def Expr.checkUpper {n : ℕ} (e : Expr n) (box : Fin n → QInterval) (q : ℚ) : Bool :=
  match e.enclose box with
  | none => false
  | some a => decide (a.hi ≤ q)

def Expr.checkStrictUpper {n : ℕ} (e : Expr n) (box : Fin n → QInterval) (q : ℚ) : Bool :=
  match e.enclose box with
  | none => false
  | some a => decide (a.hi < q)

theorem Expr.checkUpper_sound {n : ℕ} (e : Expr n) (box : Fin n → QInterval)
    (values : Fin n → ℝ) (hv : BoxContains box values) (q : ℚ)
    (h : e.checkUpper box q = true) : e.eval values ≤ (q : ℝ) := by
  cases he : e.enclose box with
  | none => simp [checkUpper, he] at h
  | some a =>
    have ha : a.hi ≤ q := by simpa only [checkUpper, he, decide_eq_true_eq] using h
    exact (e.enclose_sound box values hv he).2.trans (Rat.cast_le.mpr ha)

theorem Expr.checkStrictUpper_sound {n : ℕ} (e : Expr n) (box : Fin n → QInterval)
    (values : Fin n → ℝ) (hv : BoxContains box values) (q : ℚ)
    (h : e.checkStrictUpper box q = true) : e.eval values < (q : ℝ) := by
  cases he : e.enclose box with
  | none => simp [checkStrictUpper, he] at h
  | some a =>
    have ha : a.hi < q := by simpa only [checkStrictUpper, he, decide_eq_true_eq] using h
    exact (e.enclose_sound box values hv he).2.trans_lt (Rat.cast_lt.mpr ha)

end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.UnaryOp.enclose_sound
#print axioms SparseHalfSuite.ForestArithmetic.BinaryOp.enclose_sound
#print axioms SparseHalfSuite.ForestArithmetic.Expr.enclose_sound
#print axioms SparseHalfSuite.ForestArithmetic.Expr.checkUpper_sound
#print axioms SparseHalfSuite.ForestArithmetic.Expr.checkStrictUpper_sound
