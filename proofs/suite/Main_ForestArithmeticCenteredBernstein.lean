import Main_ForestArithmeticParametricBernstein
import Main_ForestArithmeticCentered

/-! Parametric Bernstein checking with a kernel-proved centered enclosure.
All coefficients and all repeated parameters refer to the same real point.
This sequential enclosure is not identified with the historical forward AD. -/

namespace SparseHalfSuite.ForestArithmetic

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def Expr.checkUpperCentered {n : ℕ} (e : Expr n) (axes : List (Fin n))
    (box : Fin n → QInterval) (U : ℚ) : Bool :=
  match e.encloseCentered box axes with
  | none => false
  | some a => decide (a.hi ≤ U)

def Expr.checkStrictUpperCentered {n : ℕ} (e : Expr n) (axes : List (Fin n))
    (box : Fin n → QInterval) (U : ℚ) : Bool :=
  match e.encloseCentered box axes with
  | none => false
  | some a => decide (a.hi < U)

theorem Expr.checkUpperCentered_sound {n : ℕ} (e : Expr n) (axes : List (Fin n))
    (box : Fin n → QInterval) (values : Fin n → ℝ) (hv : BoxContains box values)
    (U : ℚ) (h : e.checkUpperCentered axes box U = true) : e.eval values ≤ (U : ℝ) := by
  cases he : e.encloseCentered box axes with
  | none => simp [checkUpperCentered, he] at h
  | some a =>
    have ha : a.hi ≤ U := by simpa only [checkUpperCentered, he, decide_eq_true_eq] using h
    exact (e.encloseCentered_sound axes box values hv he).2.trans (Rat.cast_le.mpr ha)

theorem Expr.checkStrictUpperCentered_sound {n : ℕ} (e : Expr n) (axes : List (Fin n))
    (box : Fin n → QInterval) (values : Fin n → ℝ) (hv : BoxContains box values)
    (U : ℚ) (h : e.checkStrictUpperCentered axes box U = true) : e.eval values < (U : ℝ) := by
  cases he : e.encloseCentered box axes with
  | none => simp [checkStrictUpperCentered, he] at h
  | some a =>
    have ha : a.hi < U := by simpa only [checkStrictUpperCentered, he, decide_eq_true_eq] using h
    exact (e.encloseCentered_sound axes box values hv he).2.trans_lt (Rat.cast_lt.mpr ha)

theorem Expr.checkUpperCentered_substitute_sound {n m : ℕ} (e : Expr n)
    (axes : List (Fin m)) (replacements : Fin n → Expr m) (box : Fin m → QInterval)
    (values : Fin m → ℝ) (hv : BoxContains box values) (U : ℚ)
    (h : (e.substitute replacements).checkUpperCentered axes box U = true) :
    e.eval (fun i => (replacements i).eval values) ≤ (U : ℝ) := by
  simpa only [eval_substitute] using
    (e.substitute replacements).checkUpperCentered_sound axes box values hv U h

/-- Full closed-interval cubic check, with an explicit interval-order guard.
Each of the four combined Bernstein expressions is enclosed on `box` directly. -/
def checkCenteredParametricCubic {n : ℕ} (coefficients : Fin 4 → Expr n)
    (axes : List (Fin n)) (box : Fin n → QInterval) (lo hi U : ℚ) : Bool :=
  decide (lo ≤ hi) &&
    (((cubicCoeff0 lo).substitute coefficients).checkUpperCentered axes box U &&
      ((cubicCoeff1 lo hi).substitute coefficients).checkUpperCentered axes box U) &&
    (((cubicCoeff2 lo hi).substitute coefficients).checkUpperCentered axes box U &&
      ((cubicCoeff3 hi).substitute coefficients).checkUpperCentered axes box U)

/-- Quadratic analogue; the fourth coefficient is unused, just as in the
nonparametric checker. No sign restriction is imposed on any coefficient. -/
def checkCenteredParametricQuadratic {n : ℕ} (coefficients : Fin 4 → Expr n)
    (axes : List (Fin n)) (box : Fin n → QInterval) (lo hi U : ℚ) : Bool :=
  decide (lo ≤ hi) &&
    (((quadraticCoeff0 lo).substitute coefficients).checkUpperCentered axes box U &&
      (((quadraticCoeff1 lo hi).substitute coefficients).checkUpperCentered axes box U &&
        ((quadraticCoeff2 hi).substitute coefficients).checkUpperCentered axes box U))

theorem checkCenteredParametricCubic_sound {n : ℕ} (coefficients : Fin 4 → Expr n)
    (axes : List (Fin n)) (box : Fin n → QInterval) (values : Fin n → ℝ)
    (hv : BoxContains box values) (lo hi U : ℚ) (d : ℝ)
    (hd : (lo : ℝ) ≤ d ∧ d ≤ (hi : ℝ))
    (h : checkCenteredParametricCubic coefficients axes box lo hi U = true) :
    cubicValue ((coefficients 0).eval values) ((coefficients 1).eval values)
      ((coefficients 2).eval values) ((coefficients 3).eval values) d ≤ (U : ℝ) := by
  simp only [checkCenteredParametricCubic, Bool.and_eq_true] at h
  have h0 := (cubicCoeff0 lo).checkUpperCentered_substitute_sound axes coefficients box values hv U h.1.2.1
  have h1 := (cubicCoeff1 lo hi).checkUpperCentered_substitute_sound axes coefficients box values hv U h.1.2.2
  have h2 := (cubicCoeff2 lo hi).checkUpperCentered_substitute_sound axes coefficients box values hv U h.2.1
  have h3 := (cubicCoeff3 hi).checkUpperCentered_substitute_sound axes coefficients box values hv U h.2.2
  simp only [cubicCoeff0, cubicCoeff1, cubicCoeff2, cubicCoeff3, coefficientExpr,
    Expr.eval, BinaryOp.eval, Rat.cast_one, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, one_mul] at h0 h1 h2 h3
  apply cubic_bernstein_upper ((coefficients 0).eval values) ((coefficients 1).eval values)
    ((coefficients 2).eval values) ((coefficients 3).eval values)
    (lo : ℝ) (hi : ℝ) d U hd
  · nlinarith only [h0]
  · nlinarith only [h1]
  · nlinarith only [h2]
  · nlinarith only [h3]

theorem checkCenteredParametricQuadratic_sound {n : ℕ} (coefficients : Fin 4 → Expr n)
    (axes : List (Fin n)) (box : Fin n → QInterval) (values : Fin n → ℝ)
    (hv : BoxContains box values) (lo hi U : ℚ) (d : ℝ)
    (hd : (lo : ℝ) ≤ d ∧ d ≤ (hi : ℝ))
    (h : checkCenteredParametricQuadratic coefficients axes box lo hi U = true) :
    quadraticValue ((coefficients 0).eval values) ((coefficients 1).eval values)
      ((coefficients 2).eval values) d ≤ (U : ℝ) := by
  simp only [checkCenteredParametricQuadratic, Bool.and_eq_true] at h
  have h0 := (quadraticCoeff0 lo).checkUpperCentered_substitute_sound axes coefficients box values hv U h.2.1
  have h1 := (quadraticCoeff1 lo hi).checkUpperCentered_substitute_sound axes coefficients box values hv U h.2.2.1
  have h2 := (quadraticCoeff2 hi).checkUpperCentered_substitute_sound axes coefficients box values hv U h.2.2.2
  simp only [quadraticCoeff0, quadraticCoeff1, quadraticCoeff2, coefficientExpr,
    Expr.eval, BinaryOp.eval, Rat.cast_one, Rat.cast_zero, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, one_mul, zero_mul, add_zero] at h0 h1 h2
  apply quadratic_bernstein_upper ((coefficients 0).eval values) ((coefficients 1).eval values)
    ((coefficients 2).eval values) (lo : ℝ) (hi : ℝ) d U hd
  · nlinarith only [h0]
  · nlinarith only [h1]
  · nlinarith only [h2]

/-- A reversed degree interval is rejected rather than treated as a proof of
the existence of a real point. Degenerate intervals remain permitted. -/
theorem checkCenteredParametricCubic_reject_reversed {n : ℕ} (coefficients : Fin 4 → Expr n)
    (axes : List (Fin n)) (box : Fin n → QInterval) (lo hi U : ℚ) (h : hi < lo) :
    checkCenteredParametricCubic coefficients axes box lo hi U = false := by
  simp [checkCenteredParametricCubic, not_le.mpr h]

theorem checkCenteredParametricQuadratic_reject_reversed {n : ℕ} (coefficients : Fin 4 → Expr n)
    (axes : List (Fin n)) (box : Fin n → QInterval) (lo hi U : ℚ) (h : hi < lo) :
    checkCenteredParametricQuadratic coefficients axes box lo hi U = false := by
  simp [checkCenteredParametricQuadratic, not_le.mpr h]


/-- Cancellation is retained before interval evaluation. The degree interval
and the shared parameter interval are both nondegenerate. -/
def cancellationCoefficients : Fin 4 → Expr 1 :=
  fun i => if i = 0 then .var 0 else if i = 1 then .unary .neg (.var 0) else .const 0

theorem centered_bernstein_cancellation_control :
    checkCenteredParametricQuadratic cancellationCoefficients [0]
      (fun _ => (⟨1, 2⟩ : QInterval)) 1 2 0 = true := by decide +kernel

theorem ordinary_bernstein_dependency_rejection_control :
    checkParametricQuadratic cancellationCoefficients
      (fun _ => (⟨1, 2⟩ : QInterval)) 1 2 0 = false := by decide +kernel

theorem centered_bernstein_degenerate_control :
    checkCenteredParametricCubic cancellationCoefficients [0]
      (fun _ => (⟨1, 2⟩ : QInterval)) 1 1 0 = true := by decide +kernel



end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.Expr.checkUpperCentered_sound
#print axioms SparseHalfSuite.ForestArithmetic.Expr.checkStrictUpperCentered_sound
#print axioms SparseHalfSuite.ForestArithmetic.Expr.checkUpperCentered_substitute_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkCenteredParametricCubic_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkCenteredParametricQuadratic_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkCenteredParametricCubic_reject_reversed
#print axioms SparseHalfSuite.ForestArithmetic.checkCenteredParametricQuadratic_reject_reversed
#print axioms SparseHalfSuite.ForestArithmetic.centered_bernstein_cancellation_control
#print axioms SparseHalfSuite.ForestArithmetic.ordinary_bernstein_dependency_rejection_control
#print axioms SparseHalfSuite.ForestArithmetic.centered_bernstein_degenerate_control
