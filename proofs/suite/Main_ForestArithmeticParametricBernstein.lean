import Main_ForestArithmeticBernstein

/-! Parametric ordinary Bernstein checking. The polynomial coefficients are
expressions in the same real parameter valuation. Rational Bernstein linear
combinations are formed as expressions BEFORE interval evaluation. This is
not a centered or fast enclosure, nor a verifier of the complete certificate. -/

namespace SparseHalfSuite.ForestArithmetic

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Syntactic simultaneous substitution, with no evaluation or interval loss. -/
def Expr.substitute {n m : ℕ} : Expr n → (Fin n → Expr m) → Expr m
  | .const q, _ => .const q
  | .var v, replacements => replacements v
  | .unary op arg, replacements => .unary op (arg.substitute replacements)
  | .binary op left right, replacements =>
      .binary op (left.substitute replacements) (right.substitute replacements)

/-- All occurrences use one and the same valuation, including shared nuisance
parameters; no independence assumption is made about coefficient expressions. -/
theorem Expr.eval_substitute {n m : ℕ} (e : Expr n)
    (replacements : Fin n → Expr m) (values : Fin m → ℝ) :
    (e.substitute replacements).eval values =
      e.eval (fun i => (replacements i).eval values) := by
  induction e with
  | const q => rfl
  | var v => rfl
  | unary op arg ih => simp only [substitute, eval, ih]
  | binary op left right ihl ihr => simp only [substitute, eval, ihl, ihr]

/-- A checked enclosure of the substituted expression bounds its exact
composed semantics, for arbitrary real parameter values in the box. -/
theorem Expr.checkUpper_substitute_sound {n m : ℕ} (e : Expr n)
    (replacements : Fin n → Expr m) (box : Fin m → QInterval)
    (values : Fin m → ℝ) (hv : BoxContains box values) (U : ℚ)
    (h : (e.substitute replacements).checkUpper box U = true) :
    e.eval (fun i => (replacements i).eval values) ≤ (U : ℝ) := by
  simpa only [eval_substitute] using
    (e.substitute replacements).checkUpper_sound box values hv U h

/-- Full closed-interval cubic check, with an explicit interval-order guard.
Each of the four combined Bernstein expressions is enclosed on `box` directly. -/
def checkParametricCubic {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (lo hi U : ℚ) : Bool :=
  decide (lo ≤ hi) &&
    (((cubicCoeff0 lo).substitute coefficients).checkUpper box U &&
      ((cubicCoeff1 lo hi).substitute coefficients).checkUpper box U) &&
    (((cubicCoeff2 lo hi).substitute coefficients).checkUpper box U &&
      ((cubicCoeff3 hi).substitute coefficients).checkUpper box U)

/-- Quadratic analogue; the fourth coefficient is unused, just as in the
nonparametric checker. No sign restriction is imposed on any coefficient. -/
def checkParametricQuadratic {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (lo hi U : ℚ) : Bool :=
  decide (lo ≤ hi) &&
    (((quadraticCoeff0 lo).substitute coefficients).checkUpper box U &&
      (((quadraticCoeff1 lo hi).substitute coefficients).checkUpper box U &&
        ((quadraticCoeff2 hi).substitute coefficients).checkUpper box U))

theorem checkParametricCubic_sound {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (values : Fin n → ℝ)
    (hv : BoxContains box values) (lo hi U : ℚ) (d : ℝ)
    (hd : (lo : ℝ) ≤ d ∧ d ≤ (hi : ℝ))
    (h : checkParametricCubic coefficients box lo hi U = true) :
    cubicValue ((coefficients 0).eval values) ((coefficients 1).eval values)
      ((coefficients 2).eval values) ((coefficients 3).eval values) d ≤ (U : ℝ) := by
  simp only [checkParametricCubic, Bool.and_eq_true] at h
  have h0 := (cubicCoeff0 lo).checkUpper_substitute_sound coefficients box values hv U h.1.2.1
  have h1 := (cubicCoeff1 lo hi).checkUpper_substitute_sound coefficients box values hv U h.1.2.2
  have h2 := (cubicCoeff2 lo hi).checkUpper_substitute_sound coefficients box values hv U h.2.1
  have h3 := (cubicCoeff3 hi).checkUpper_substitute_sound coefficients box values hv U h.2.2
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

theorem checkParametricQuadratic_sound {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (values : Fin n → ℝ)
    (hv : BoxContains box values) (lo hi U : ℚ) (d : ℝ)
    (hd : (lo : ℝ) ≤ d ∧ d ≤ (hi : ℝ))
    (h : checkParametricQuadratic coefficients box lo hi U = true) :
    quadraticValue ((coefficients 0).eval values) ((coefficients 1).eval values)
      ((coefficients 2).eval values) d ≤ (U : ℝ) := by
  simp only [checkParametricQuadratic, Bool.and_eq_true] at h
  have h0 := (quadraticCoeff0 lo).checkUpper_substitute_sound coefficients box values hv U h.2.1
  have h1 := (quadraticCoeff1 lo hi).checkUpper_substitute_sound coefficients box values hv U h.2.2.1
  have h2 := (quadraticCoeff2 hi).checkUpper_substitute_sound coefficients box values hv U h.2.2.2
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
theorem checkParametricCubic_reject_reversed {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (lo hi U : ℚ) (h : hi < lo) :
    checkParametricCubic coefficients box lo hi U = false := by
  simp [checkParametricCubic, not_le.mpr h]

theorem checkParametricQuadratic_reject_reversed {n : ℕ} (coefficients : Fin 4 → Expr n)
    (box : Fin n → QInterval) (lo hi U : ℚ) (h : hi < lo) :
    checkParametricQuadratic coefficients box lo hi U = false := by
  simp [checkParametricQuadratic, not_le.mpr h]

/-- Kernel-reduced controls use the actual Boolean checker, without native
evaluation. The first polynomial is `-1-d^2`, so coefficients may be negative. -/
theorem parametric_negative_control :
    checkParametricQuadratic
      (fun i => Expr.const (if i = 0 ∨ i = 2 then -1 else 0) : Fin 4 → Expr 0)
      (fun i => Fin.elim0 i) 0 1 (-1) = true := by decide +kernel

theorem parametric_degenerate_control :
    checkParametricCubic
      (fun i => Expr.const (if i = 0 then 1 else if i = 1 then -2 else 0) : Fin 4 → Expr 0)
      (fun i => Fin.elim0 i) 1 1 (-1) = true := by decide +kernel

/-- One unrestricted real nuisance parameter in [-1,1] is shared by c0 and
c1. The check supplies an ordinary, possibly loose, bound, not independence. -/
theorem parametric_shared_parameter_control :
    checkParametricCubic
      (fun i => if i = 0 then Expr.var 0 else if i = 1 then Expr.unary .neg (.var 0)
        else Expr.const 0 : Fin 4 → Expr 1)
      (fun _ => (⟨-1, 1⟩ : QInterval)) 0 1 2 = true := by decide +kernel


end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.Expr.eval_substitute
#print axioms SparseHalfSuite.ForestArithmetic.Expr.checkUpper_substitute_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkParametricCubic_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkParametricQuadratic_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkParametricCubic_reject_reversed
#print axioms SparseHalfSuite.ForestArithmetic.checkParametricQuadratic_reject_reversed
#print axioms SparseHalfSuite.ForestArithmetic.parametric_negative_control
#print axioms SparseHalfSuite.ForestArithmetic.parametric_degenerate_control
#print axioms SparseHalfSuite.ForestArithmetic.parametric_shared_parameter_control
