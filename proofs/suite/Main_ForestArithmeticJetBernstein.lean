import Main_ForestArithmeticForwardJet
import Main_ForestArithmeticBernstein

/-! Bernstein checking that reuses four computed forward jets. Each coefficient
AST is interpreted once. The rational linear combinations use raw jet
operations, followed by ONE Taylor clip of the combined jet. No historical
Python equivalence, performance claim, or complete certificate is asserted. -/

namespace SparseHalfSuite.ForestArithmetic

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Four successful forward computations are retained, rather than enclosing
each complete Bernstein coefficient expression again. -/
def coefficientForwardJets {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) : Option (Fin 4 → JetData n) := do
  let a ← (coefficients 0).forwardJet box axes
  let b ← (coefficients 1).forwardJet box axes
  let c ← (coefficients 2).forwardJet box axes
  let d ← (coefficients 3).forwardJet box axes
  pure (fun v => match v.val with | 0 => a | 1 => b | 2 => c | _ => d)

theorem coefficientForwardJets_sound {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) {jets : Fin 4 → JetData n}
    (h : coefficientForwardJets coefficients box axes = some jets) :
    ∀ i, JetSound box axes (fun values => (coefficients i).eval values) (jets i) := by
  cases h0 : (coefficients 0).forwardJet box axes with
  | none => simp [coefficientForwardJets, h0] at h
  | some a =>
    cases h1 : (coefficients 1).forwardJet box axes with
    | none => simp [coefficientForwardJets, h0, h1] at h
    | some b =>
      cases h2 : (coefficients 2).forwardJet box axes with
      | none => simp [coefficientForwardJets, h0, h1, h2] at h
      | some c =>
        cases h3 : (coefficients 3).forwardJet box axes with
        | none => simp [coefficientForwardJets, h0, h1, h2, h3] at h
        | some d =>
          simp [coefficientForwardJets, h0, h1, h2, h3] at h
          cases h
          simp only [Fin.forall_fin_succ, Fin.forall_fin_one]
          exact ⟨(coefficients 0).forwardJet_sound box axes h0,
            (coefficients 1).forwardJet_sound box axes h1,
            (coefficients 2).forwardJet_sound box axes h2,
            (coefficients 3).forwardJet_sound box axes h3, fun i => Fin.elim0 i⟩

/-- All additions and multiplications here are RAW, with no intermediate clip.
The four original jets can therefore be shared by every Bernstein coefficient. -/
def rawWeightedFour {n : ℕ} (jets : Fin 4 → JetData n) (q0 q1 q2 q3 : ℚ) : JetData n :=
  ((((JetData.constant q0).mul (jets 0)).add ((JetData.constant q1).mul (jets 1))).add
    ((JetData.constant q2).mul (jets 2))).add ((JetData.constant q3).mul (jets 3))

theorem rawWeightedFour_sound {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (jets : Fin 4 → JetData n)
    (hj : ∀ i, JetSound box axes (fun values => (coefficients i).eval values) (jets i))
    (q0 q1 q2 q3 : ℚ) :
    JetSound box axes
      (fun values => (coefficientExpr q0 q1 q2 q3).eval
        (fun i => (coefficients i).eval values)) (rawWeightedFour jets q0 q1 q2 q3) := by
  have h0 := (JetSound.constant box axes q0).mul (hj 0)
  have h1 := (JetSound.constant box axes q1).mul (hj 1)
  have h2 := (JetSound.constant box axes q2).mul (hj 2)
  have h3 := (JetSound.constant box axes q3).mul (hj 3)
  simpa only [rawWeightedFour, coefficientExpr, Expr.eval, BinaryOp.eval] using
    ((h0.add h1).add h2).add h3

/-- Only the final weighted jet is clipped. The comparison is exact rational
arithmetic on the computed value interval, with all signs allowed. -/
def checkWeightedFour {n : ℕ} (jets : Fin 4 → JetData n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (U q0 q1 q2 q3 : ℚ) : Bool :=
  decide (((rawWeightedFour jets q0 q1 q2 q3).clip box axes).valueInterval.hi ≤ U)

theorem checkWeightedFour_sound {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (jets : Fin 4 → JetData n)
    (hj : ∀ i, JetSound box axes (fun values => (coefficients i).eval values) (jets i))
    (values : Fin n → ℝ) (hv : BoxContains box values) (U q0 q1 q2 q3 : ℚ)
    (h : checkWeightedFour jets box axes U q0 q1 q2 q3 = true) :
    (coefficientExpr q0 q1 q2 q3).eval (fun i => (coefficients i).eval values) ≤ (U : ℝ) := by
  have hupper : ((rawWeightedFour jets q0 q1 q2 q3).clip box axes).valueInterval.hi ≤ U := by
    simpa only [checkWeightedFour, decide_eq_true_eq] using h
  have hclip := (rawWeightedFour_sound coefficients box axes jets hj q0 q1 q2 q3).clip
  exact (hclip.value_contains values hv).2.trans (Rat.cast_le.mpr hupper)

def checkCubicJetData {n : ℕ} (jets : Fin 4 → JetData n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (lo hi U : ℚ) : Bool :=
  (checkWeightedFour jets box axes U 1 lo (lo ^ 2) (lo ^ 3) &&
    checkWeightedFour jets box axes U 1 (lo + (hi - lo) / 3)
      (lo ^ 2 + 2 * lo * (hi - lo) / 3) (lo ^ 3 + lo ^ 2 * (hi - lo))) &&
  (checkWeightedFour jets box axes U 1 (lo + 2 * (hi - lo) / 3)
      (lo ^ 2 + 4 * lo * (hi - lo) / 3 + (hi - lo) ^ 2 / 3)
      (lo ^ 3 + 2 * lo ^ 2 * (hi - lo) + lo * (hi - lo) ^ 2) &&
    checkWeightedFour jets box axes U 1 hi (hi ^ 2) (hi ^ 3))

def checkQuadraticJetData {n : ℕ} (jets : Fin 4 → JetData n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (lo hi U : ℚ) : Bool :=
  checkWeightedFour jets box axes U 1 lo (lo ^ 2) 0 &&
    (checkWeightedFour jets box axes U 1 (lo + (hi - lo) / 2)
      (lo ^ 2 + lo * (hi - lo)) 0 &&
      checkWeightedFour jets box axes U 1 hi (hi ^ 2) 0)

/-- The quadratic interface actually replaces the fourth AST by zero before
computation; unsupported operations in that irrelevant input are not visited. -/
def quadraticCoefficientInput {n : ℕ} (coefficients : Fin 4 → Expr n) : Fin 4 → Expr n :=
  fun v => match v.val with
  | 0 => coefficients 0
  | 1 => coefficients 1
  | 2 => coefficients 2
  | _ => .const 0

def checkJetParametricCubic {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (lo hi U : ℚ) : Bool :=
  decide (lo ≤ hi) && match coefficientForwardJets coefficients box axes with
    | none => false
    | some jets => checkCubicJetData jets box axes lo hi U

def checkJetParametricQuadratic {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (lo hi U : ℚ) : Bool :=
  decide (lo ≤ hi) && match coefficientForwardJets (quadraticCoefficientInput coefficients) box axes with
    | none => false
    | some jets => checkQuadraticJetData jets box axes lo hi U

theorem checkJetParametricCubic_sound {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (lo hi U : ℚ)
    (values : Fin n → ℝ) (hv : BoxContains box values) (d : ℝ)
    (hd : (lo : ℝ) ≤ d ∧ d ≤ (hi : ℝ))
    (h : checkJetParametricCubic coefficients box axes lo hi U = true) :
    cubicValue ((coefficients 0).eval values) ((coefficients 1).eval values)
      ((coefficients 2).eval values) ((coefficients 3).eval values) d ≤ (U : ℝ) := by
  simp only [checkJetParametricCubic, Bool.and_eq_true] at h
  cases hj : coefficientForwardJets coefficients box axes with
  | none => simp [hj] at h
  | some jets =>
    have hc : checkCubicJetData jets box axes lo hi U = true := by simpa only [hj] using h.2
    have hsound := coefficientForwardJets_sound coefficients box axes hj
    simp only [checkCubicJetData, Bool.and_eq_true] at hc
    have h0 := checkWeightedFour_sound coefficients box axes jets hsound values hv U
      1 lo (lo ^ 2) (lo ^ 3) hc.1.1
    have h1 := checkWeightedFour_sound coefficients box axes jets hsound values hv U
      1 (lo + (hi - lo) / 3) (lo ^ 2 + 2 * lo * (hi - lo) / 3)
      (lo ^ 3 + lo ^ 2 * (hi - lo)) hc.1.2
    have h2 := checkWeightedFour_sound coefficients box axes jets hsound values hv U
      1 (lo + 2 * (hi - lo) / 3)
      (lo ^ 2 + 4 * lo * (hi - lo) / 3 + (hi - lo) ^ 2 / 3)
      (lo ^ 3 + 2 * lo ^ 2 * (hi - lo) + lo * (hi - lo) ^ 2) hc.2.1
    have h3 := checkWeightedFour_sound coefficients box axes jets hsound values hv U
      1 hi (hi ^ 2) (hi ^ 3) hc.2.2
    simp only [coefficientExpr, Expr.eval, BinaryOp.eval, Rat.cast_one, Rat.cast_add,
      Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, one_mul] at h0 h1 h2 h3
    apply cubic_bernstein_upper ((coefficients 0).eval values) ((coefficients 1).eval values)
      ((coefficients 2).eval values) ((coefficients 3).eval values) (lo : ℝ) (hi : ℝ) d U hd
    · nlinarith only [h0]
    · nlinarith only [h1]
    · nlinarith only [h2]
    · nlinarith only [h3]

theorem checkJetParametricQuadratic_sound {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (lo hi U : ℚ)
    (values : Fin n → ℝ) (hv : BoxContains box values) (d : ℝ)
    (hd : (lo : ℝ) ≤ d ∧ d ≤ (hi : ℝ))
    (h : checkJetParametricQuadratic coefficients box axes lo hi U = true) :
    quadraticValue ((coefficients 0).eval values) ((coefficients 1).eval values)
      ((coefficients 2).eval values) d ≤ (U : ℝ) := by
  simp only [checkJetParametricQuadratic, Bool.and_eq_true] at h
  cases hj : coefficientForwardJets (quadraticCoefficientInput coefficients) box axes with
  | none => simp [hj] at h
  | some jets =>
    have hc : checkQuadraticJetData jets box axes lo hi U = true := by simpa only [hj] using h.2
    have hsound := coefficientForwardJets_sound (quadraticCoefficientInput coefficients) box axes hj
    simp only [checkQuadraticJetData, Bool.and_eq_true] at hc
    have h0 := checkWeightedFour_sound (quadraticCoefficientInput coefficients) box axes jets hsound
      values hv U 1 lo (lo ^ 2) 0 hc.1
    have h1 := checkWeightedFour_sound (quadraticCoefficientInput coefficients) box axes jets hsound
      values hv U 1 (lo + (hi - lo) / 2) (lo ^ 2 + lo * (hi - lo)) 0 hc.2.1
    have h2 := checkWeightedFour_sound (quadraticCoefficientInput coefficients) box axes jets hsound
      values hv U 1 hi (hi ^ 2) 0 hc.2.2
    simp only [coefficientExpr, Expr.eval, BinaryOp.eval, quadraticCoefficientInput,
      Rat.cast_one, Rat.cast_zero, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat, one_mul, zero_mul, add_zero] at h0 h1 h2
    apply quadratic_bernstein_upper ((coefficients 0).eval values) ((coefficients 1).eval values)
      ((coefficients 2).eval values) (lo : ℝ) (hi : ℝ) d U hd
    · nlinarith only [h0]
    · nlinarith only [h1]
    · nlinarith only [h2]

theorem checkJetParametricCubic_reject_reversed {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (lo hi U : ℚ) (h : hi < lo) :
    checkJetParametricCubic coefficients box axes lo hi U = false := by
  simp [checkJetParametricCubic, not_le.mpr h]

theorem checkJetParametricQuadratic_reject_reversed {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (axes : List (Fin n)) (lo hi U : ℚ) (h : hi < lo) :
    checkJetParametricQuadratic coefficients box axes lo hi U = false := by
  simp [checkJetParametricQuadratic, not_le.mpr h]

namespace JetBernsteinControls

def unitBox : Fin 1 → QInterval := fun _ => ⟨1, 2⟩
def cancellation : Fin 4 → Expr 1 := fun v => match v.val with
  | 0 => .var 0 | 1 => .unary .neg (.var 0) | _ => .const 0

theorem cancellation_checked :
    checkJetParametricQuadratic cancellation unitBox [0] 1 2 0 = true := by decide +kernel

theorem cancellation_cubic_checked :
    checkJetParametricCubic cancellation unitBox [0] 1 2 0 = true := by decide +kernel

theorem degenerate_checked :
    checkJetParametricCubic cancellation unitBox [0] 1 1 0 = true := by decide +kernel

theorem repeated_axis_checked :
    checkJetParametricQuadratic cancellation unitBox [0, 0] 1 2 0 = true := by decide +kernel

def signedCoefficients : Fin 4 → Expr 1 := fun v => match v.val with
  | 0 => .const (-1) | 1 => .const 0 | 2 => .const (-1) | _ => .unary .abs (.var 0)

theorem signed_and_unused_fourth_checked :
    checkJetParametricQuadratic signedCoefficients unitBox [0] 0 1 (-1) = true := by decide +kernel

end JetBernsteinControls


end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.coefficientForwardJets_sound
#print axioms SparseHalfSuite.ForestArithmetic.rawWeightedFour_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkWeightedFour_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkJetParametricCubic_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkJetParametricQuadratic_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkJetParametricCubic_reject_reversed
#print axioms SparseHalfSuite.ForestArithmetic.checkJetParametricQuadratic_reject_reversed
#print axioms SparseHalfSuite.ForestArithmetic.JetBernsteinControls.cancellation_checked
#print axioms SparseHalfSuite.ForestArithmetic.JetBernsteinControls.cancellation_cubic_checked
#print axioms SparseHalfSuite.ForestArithmetic.JetBernsteinControls.degenerate_checked
#print axioms SparseHalfSuite.ForestArithmetic.JetBernsteinControls.repeated_axis_checked
#print axioms SparseHalfSuite.ForestArithmetic.JetBernsteinControls.signed_and_unused_fourth_checked
