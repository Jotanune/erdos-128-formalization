import Main_ForestArithmeticJet
import Main_ForestArithmeticTaylor

namespace SparseHalfSuite.ForestArithmetic

/-- The local forward-mode Taylor cut. The raw node's center and gradient
are retained; every parent operation consumes this reduced value interval. -/
def JetData.clip {n : ℕ} (jet : JetData n) (box : Fin n → QInterval)
    (axes : List (Fin n)) : JetData n :=
  ⟨jet.valueInterval.intersection
      (jet.centerInterval.add (taylorDeviation box jet.gradient axes)),
    jet.centerInterval, jet.gradient⟩

namespace JetSound

/-- A real multiaxis Taylor theorem justifies the local intersection, including
untracked nuisance coordinates and repeated tracked axes. -/
theorem clip {n : ℕ} {box : Fin n → QInterval} {axes : List (Fin n)}
    {f : (Fin n → ℝ) → ℝ} {jet : JetData n}
    (hjet : JetSound box axes f jet) : JetSound box axes f (jet.clip box axes) := by
  refine ⟨?_, hjet.center_contains, hjet.derivative_contains⟩
  intro values hv
  exact QInterval.intersection_contains (hjet.value_contains values hv)
    (taylor_contains f box jet.gradient axes values hv jet.centerInterval
      (hjet.center_contains values hv) hjet.derivative_contains)

end JetSound

/-- A total computable forward interpreter. Unsupported nonsmooth operations
return none. Power zero does not inspect its child because its real function
is identically one. All other successful nodes are clipped immediately. -/
def Expr.forwardJet {n : ℕ} (box : Fin n → QInterval) (axes : List (Fin n)) :
    Expr n → Option (JetData n)
  | .const q => some ((JetData.constant q).clip box axes)
  | .var v => some ((JetData.variableJet box axes v).clip box axes)
  | .unary .neg arg => do
      let a ← arg.forwardJet box axes
      pure (a.neg.clip box axes)
  | .unary .abs _ => none
  | .unary (.powNonnegative 0) _ => some ((JetData.constant 1).clip box axes)
  | .unary (.powNonnegative (k + 1)) arg => do
      let a ← arg.forwardJet box axes
      if 0 ≤ a.valueInterval.lo ∧ 0 ≤ a.centerInterval.lo then
        some ((a.powNonnegative (k + 1)).clip box axes)
      else none
  | .binary .add left right => do
      let a ← left.forwardJet box axes
      let b ← right.forwardJet box axes
      pure ((a.add b).clip box axes)
  | .binary .mul left right => do
      let a ← left.forwardJet box axes
      let b ← right.forwardJet box axes
      pure ((a.mul b).clip box axes)
  | .binary .divPositive left right => do
      let a ← left.forwardJet box axes
      let b ← right.forwardJet box axes
      if 0 < b.valueInterval.lo ∧ 0 < b.centerInterval.lo then
        some ((a.divPositive b).clip box axes)
      else none
  | .binary .minimum _ _ => none
  | .binary .maximum _ _ => none

/-- Every successful forward run proves all three invariants for the actual
real expression. In particular the derivatives are proved by structural
induction; no differentiability or final enclosure is an input premise. -/
theorem Expr.forwardJet_sound {n : ℕ} (e : Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) {jet : JetData n}
    (h : e.forwardJet box axes = some jet) :
    JetSound box axes (fun values => e.eval values) jet := by
  induction e generalizing jet with
  | const q =>
    simp only [forwardJet, Option.some.injEq] at h
    subst jet
    exact (JetSound.constant box axes q).clip
  | var v =>
    simp only [forwardJet, Option.some.injEq] at h
    subst jet
    exact (JetSound.variableJet box axes v).clip
  | unary op arg ih =>
    cases op with
    | abs => simp [forwardJet] at h
    | neg =>
      cases ha : arg.forwardJet box axes with
      | none => simp [forwardJet, ha] at h
      | some a =>
        simp [forwardJet, ha] at h
        subst jet
        simpa only [eval, UnaryOp.eval] using (ih ha).neg.clip
    | powNonnegative k =>
      cases k with
      | zero =>
        simp only [forwardJet, Option.some.injEq] at h
        subst jet
        simpa only [eval, UnaryOp.eval, pow_zero, Rat.cast_one] using
          (JetSound.constant box axes (1 : ℚ)).clip
      | succ k =>
        cases ha : arg.forwardJet box axes with
        | none => simp [forwardJet, ha] at h
        | some a =>
          by_cases hpos : 0 ≤ a.valueInterval.lo ∧ 0 ≤ a.centerInterval.lo
          · simp [forwardJet, ha, hpos] at h
            subst jet
            simpa only [eval, UnaryOp.eval] using
              ((ih ha).powNonnegative hpos.1 hpos.2 (k + 1)).clip
          · simp [forwardJet, ha, hpos] at h
  | binary op left right ihl ihr =>
    cases op with
    | minimum => simp [forwardJet] at h
    | maximum => simp [forwardJet] at h
    | add =>
      cases hl : left.forwardJet box axes with
      | none => simp [forwardJet, hl] at h
      | some a =>
        cases hr : right.forwardJet box axes with
        | none => simp [forwardJet, hl, hr] at h
        | some b =>
          simp [forwardJet, hl, hr] at h
          subst jet
          simpa only [eval, BinaryOp.eval] using ((ihl hl).add (ihr hr)).clip
    | mul =>
      cases hl : left.forwardJet box axes with
      | none => simp [forwardJet, hl] at h
      | some a =>
        cases hr : right.forwardJet box axes with
        | none => simp [forwardJet, hl, hr] at h
        | some b =>
          simp [forwardJet, hl, hr] at h
          subst jet
          simpa only [eval, BinaryOp.eval] using ((ihl hl).mul (ihr hr)).clip
    | divPositive =>
      cases hl : left.forwardJet box axes with
      | none => simp [forwardJet, hl] at h
      | some a =>
        cases hr : right.forwardJet box axes with
        | none => simp [forwardJet, hl, hr] at h
        | some b =>
          by_cases hpos : 0 < b.valueInterval.lo ∧ 0 < b.centerInterval.lo
          · simp [forwardJet, hl, hr, hpos] at h
            subst jet
            simpa only [eval, BinaryOp.eval] using
              ((ihl hl).divPositive (ihr hr) hpos.1 hpos.2).clip
          · simp [forwardJet, hl, hr, hpos] at h

def Expr.checkForwardUpper {n : ℕ} (e : Expr n) (box : Fin n → QInterval)
    (axes : List (Fin n)) (upper : ℚ) : Bool :=
  match e.forwardJet box axes with
  | none => false
  | some jet => decide (jet.valueInterval.hi ≤ upper)

/-- The checker conclusion quantifies over every real point of the box. -/
theorem Expr.checkForwardUpper_sound {n : ℕ} (e : Expr n) (box : Fin n → QInterval)
    (axes : List (Fin n)) (upper : ℚ) (values : Fin n → ℝ)
    (hv : BoxContains box values) (h : e.checkForwardUpper box axes upper = true) :
    e.eval values ≤ (upper : ℝ) := by
  cases hj : e.forwardJet box axes with
  | none => simp [checkForwardUpper, hj] at h
  | some jet =>
    have hupper : jet.valueInterval.hi ≤ upper := by
      simpa only [checkForwardUpper, hj, decide_eq_true_eq] using h
    exact ((e.forwardJet_sound box axes hj).value_contains values hv).2.trans
      (Rat.cast_le.mpr hupper)

namespace ForwardJetControls

def unitBox : Fin 1 → QInterval := fun _ => ⟨1, 2⟩
def cancellation : Expr 1 := .binary .add (.var 0) (.unary .neg (.var 0))

theorem cancellation_upper : cancellation.checkForwardUpper unitBox [0] 0 = true := by decide +kernel

theorem repeated_axis_upper : cancellation.checkForwardUpper unitBox [0, 0] 0 = true := by decide +kernel

def nuisanceBox : Fin 2 → QInterval := fun i => if i = 0 then ⟨1, 2⟩ else ⟨2, 3⟩

theorem nuisance_not_frozen :
    (Expr.var (1 : Fin 2)).checkForwardUpper nuisanceBox [0] (5 / 2) = false := by decide +kernel

def zeroDenominator : Expr 1 := .binary .divPositive (.const 1) (.const 0)

theorem division_zero_rejected : (zeroDenominator.forwardJet unitBox [0]).isNone = true := by decide +kernel

def negativeDenominator : Expr 1 := .binary .divPositive (.const 1) (.const (-1))

theorem division_negative_rejected : (negativeDenominator.forwardJet unitBox [0]).isNone = true := by decide +kernel

def nonsmooth : Expr 1 := .unary .abs (.var 0)

theorem nonsmooth_rejected : (nonsmooth.forwardJet unitBox [0]).isNone = true := by decide +kernel

theorem zero_power_cuts_unsupported :
    (Expr.unary (.powNonnegative 0) nonsmooth).checkForwardUpper unitBox [0] 1 = true := by decide +kernel

def reciprocal : Expr 1 := .binary .divPositive (.const 1) (.var 0)

theorem reciprocal_gradient_sign :
    ((reciprocal.forwardJet unitBox [0]).map (fun jet => jet.gradient 0)) =
      some (⟨-1, -(1 / 4)⟩ : QInterval) := by decide +kernel

def square : Expr 1 := .unary (.powNonnegative 2) (.var 0)

theorem square_gradient :
    ((square.forwardJet unitBox [0]).map (fun jet => jet.gradient 0)) =
      some (⟨2, 4⟩ : QInterval) := by decide +kernel

end ForwardJetControls


end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.JetSound.clip
#print axioms SparseHalfSuite.ForestArithmetic.Expr.forwardJet_sound
#print axioms SparseHalfSuite.ForestArithmetic.Expr.checkForwardUpper_sound
#print axioms SparseHalfSuite.ForestArithmetic.ForwardJetControls.cancellation_upper
#print axioms SparseHalfSuite.ForestArithmetic.ForwardJetControls.repeated_axis_upper
#print axioms SparseHalfSuite.ForestArithmetic.ForwardJetControls.nuisance_not_frozen
#print axioms SparseHalfSuite.ForestArithmetic.ForwardJetControls.division_zero_rejected
#print axioms SparseHalfSuite.ForestArithmetic.ForwardJetControls.division_negative_rejected
#print axioms SparseHalfSuite.ForestArithmetic.ForwardJetControls.nonsmooth_rejected
#print axioms SparseHalfSuite.ForestArithmetic.ForwardJetControls.zero_power_cuts_unsupported
#print axioms SparseHalfSuite.ForestArithmetic.ForwardJetControls.reciprocal_gradient_sign
#print axioms SparseHalfSuite.ForestArithmetic.ForwardJetControls.square_gradient
