import Main_ForestArithmeticExpressions

/-! Continuous Bernstein bounds in degrees two and three. These are the
degrees used by the ordinary double-dual polynomial majorants. The bounds
apply on a full closed real interval, including a degenerate interval. -/

namespace SparseHalfSuite.ForestArithmetic

theorem exists_unit_affine {lo hi d : ℝ} (hd : lo ≤ d ∧ d ≤ hi) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ d = (1 - t) * lo + t * hi := by
  by_cases h : lo = hi
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    linarith only [hd.1, hd.2, h]
  · have hp : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (hd.1.trans hd.2) h)
    refine ⟨(d - lo) / (hi - lo), div_nonneg (sub_nonneg.mpr hd.1) hp.le, ?_, ?_⟩
    · exact (div_le_one hp).mpr (by linarith only [hd.2])
    · field_simp [ne_of_gt hp]
      ring

noncomputable def quadraticValue (c0 c1 c2 d : ℝ) : ℝ := c0 + c1 * d + c2 * d ^ 2
noncomputable def cubicValue (c0 c1 c2 c3 d : ℝ) : ℝ :=
  c0 + c1 * d + c2 * d ^ 2 + c3 * d ^ 3

theorem quadratic_bernstein_upper (c0 c1 c2 lo hi d U : ℝ)
    (hd : lo ≤ d ∧ d ≤ hi)
    (h0 : c0 + c1 * lo + c2 * lo ^ 2 ≤ U)
    (h1 : c0 + c1 * (lo + (hi - lo) / 2) + c2 * (lo ^ 2 + lo * (hi - lo)) ≤ U)
    (h2 : c0 + c1 * hi + c2 * hi ^ 2 ≤ U) : quadraticValue c0 c1 c2 d ≤ U := by
  rcases exists_unit_affine hd with ⟨t, ht0, ht1, hdt⟩
  have hw0 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
  have hw1 : 0 ≤ 2 * t * (1 - t) := mul_nonneg (mul_nonneg (by norm_num) ht0) (sub_nonneg.mpr ht1)
  have hw2 : 0 ≤ t ^ 2 := sq_nonneg _
  rw [hdt]
  calc
    quadraticValue c0 c1 c2 ((1 - t) * lo + t * hi) =
        (1 - t) ^ 2 * (c0 + c1 * lo + c2 * lo ^ 2) +
        2 * t * (1 - t) * (c0 + c1 * (lo + (hi - lo) / 2) + c2 * (lo ^ 2 + lo * (hi - lo))) +
        t ^ 2 * (c0 + c1 * hi + c2 * hi ^ 2) := by unfold quadraticValue; ring
    _ ≤ (1 - t) ^ 2 * U + 2 * t * (1 - t) * U + t ^ 2 * U :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 hw0)
        (mul_le_mul_of_nonneg_left h1 hw1)) (mul_le_mul_of_nonneg_left h2 hw2)
    _ = U := by ring

theorem cubic_bernstein_upper (c0 c1 c2 c3 lo hi d U : ℝ)
    (hd : lo ≤ d ∧ d ≤ hi)
    (h0 : c0 + c1 * lo + c2 * lo ^ 2 + c3 * lo ^ 3 ≤ U)
    (h1 : c0 + c1 * (lo + (hi - lo) / 3) +
      c2 * (lo ^ 2 + 2 * lo * (hi - lo) / 3) +
      c3 * (lo ^ 3 + lo ^ 2 * (hi - lo)) ≤ U)
    (h2 : c0 + c1 * (lo + 2 * (hi - lo) / 3) +
      c2 * (lo ^ 2 + 4 * lo * (hi - lo) / 3 + (hi - lo) ^ 2 / 3) +
      c3 * (lo ^ 3 + 2 * lo ^ 2 * (hi - lo) + lo * (hi - lo) ^ 2) ≤ U)
    (h3 : c0 + c1 * hi + c2 * hi ^ 2 + c3 * hi ^ 3 ≤ U) :
    cubicValue c0 c1 c2 c3 d ≤ U := by
  rcases exists_unit_affine hd with ⟨t, ht0, ht1, hdt⟩
  have hmt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hw0 : 0 ≤ (1 - t) ^ 3 := pow_nonneg hmt _
  have hw1 : 0 ≤ 3 * t * (1 - t) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) ht0) (sq_nonneg _)
  have hw2 : 0 ≤ 3 * t ^ 2 * (1 - t) := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hmt
  have hw3 : 0 ≤ t ^ 3 := pow_nonneg ht0 _
  rw [hdt]
  calc
    cubicValue c0 c1 c2 c3 ((1 - t) * lo + t * hi) =
        (1 - t) ^ 3 * (c0 + c1 * lo + c2 * lo ^ 2 + c3 * lo ^ 3) +
        3 * t * (1 - t) ^ 2 * (c0 + c1 * (lo + (hi - lo) / 3) +
          c2 * (lo ^ 2 + 2 * lo * (hi - lo) / 3) + c3 * (lo ^ 3 + lo ^ 2 * (hi - lo))) +
        3 * t ^ 2 * (1 - t) * (c0 + c1 * (lo + 2 * (hi - lo) / 3) +
          c2 * (lo ^ 2 + 4 * lo * (hi - lo) / 3 + (hi - lo) ^ 2 / 3) +
          c3 * (lo ^ 3 + 2 * lo ^ 2 * (hi - lo) + lo * (hi - lo) ^ 2)) +
        t ^ 3 * (c0 + c1 * hi + c2 * hi ^ 2 + c3 * hi ^ 3) := by unfold cubicValue; ring
    _ ≤ (1 - t) ^ 3 * U + 3 * t * (1 - t) ^ 2 * U + 3 * t ^ 2 * (1 - t) * U + t ^ 3 * U :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 hw0)
        (mul_le_mul_of_nonneg_left h1 hw1)) (mul_le_mul_of_nonneg_left h2 hw2))
        (mul_le_mul_of_nonneg_left h3 hw3)
    _ = U := by ring

/-- A rational linear combination of the four real coefficients. -/
def coefficientExpr (a0 a1 a2 a3 : ℚ) : Expr 4 :=
  .binary .add
    (.binary .add
      (.binary .add (.binary .mul (.const a0) (.var 0)) (.binary .mul (.const a1) (.var 1)))
      (.binary .mul (.const a2) (.var 2)))
    (.binary .mul (.const a3) (.var 3))

def cubicCoeff0 (lo : ℚ) : Expr 4 := coefficientExpr 1 lo (lo ^ 2) (lo ^ 3)
def cubicCoeff1 (lo hi : ℚ) : Expr 4 :=
  coefficientExpr 1 (lo + (hi - lo) / 3) (lo ^ 2 + 2 * lo * (hi - lo) / 3)
    (lo ^ 3 + lo ^ 2 * (hi - lo))
def cubicCoeff2 (lo hi : ℚ) : Expr 4 :=
  coefficientExpr 1 (lo + 2 * (hi - lo) / 3)
    (lo ^ 2 + 4 * lo * (hi - lo) / 3 + (hi - lo) ^ 2 / 3)
    (lo ^ 3 + 2 * lo ^ 2 * (hi - lo) + lo * (hi - lo) ^ 2)
def cubicCoeff3 (hi : ℚ) : Expr 4 := coefficientExpr 1 hi (hi ^ 2) (hi ^ 3)

def checkCubic (coefficients : Fin 4 → QInterval) (lo hi U : ℚ) : Bool :=
  ((cubicCoeff0 lo).checkUpper coefficients U && (cubicCoeff1 lo hi).checkUpper coefficients U) &&
    ((cubicCoeff2 lo hi).checkUpper coefficients U && (cubicCoeff3 hi).checkUpper coefficients U)

def quadraticCoeff0 (lo : ℚ) : Expr 4 := coefficientExpr 1 lo (lo ^ 2) 0
def quadraticCoeff1 (lo hi : ℚ) : Expr 4 :=
  coefficientExpr 1 (lo + (hi - lo) / 2) (lo ^ 2 + lo * (hi - lo)) 0
def quadraticCoeff2 (hi : ℚ) : Expr 4 := coefficientExpr 1 hi (hi ^ 2) 0

def checkQuadratic (coefficients : Fin 4 → QInterval) (lo hi U : ℚ) : Bool :=
  (quadraticCoeff0 lo).checkUpper coefficients U &&
    ((quadraticCoeff1 lo hi).checkUpper coefficients U && (quadraticCoeff2 hi).checkUpper coefficients U)

theorem checkCubic_sound (coefficients : Fin 4 → QInterval) (c : Fin 4 → ℝ)
    (hc : BoxContains coefficients c) (lo hi U : ℚ) (d : ℝ)
    (hd : (lo : ℝ) ≤ d ∧ d ≤ (hi : ℝ))
    (h : checkCubic coefficients lo hi U = true) :
    cubicValue (c 0) (c 1) (c 2) (c 3) d ≤ (U : ℝ) := by
  simp only [checkCubic, Bool.and_eq_true] at h
  have h0 := (cubicCoeff0 lo).checkUpper_sound coefficients c hc U h.1.1
  have h1 := (cubicCoeff1 lo hi).checkUpper_sound coefficients c hc U h.1.2
  have h2 := (cubicCoeff2 lo hi).checkUpper_sound coefficients c hc U h.2.1
  have h3 := (cubicCoeff3 hi).checkUpper_sound coefficients c hc U h.2.2
  simp only [cubicCoeff0, cubicCoeff1, cubicCoeff2, cubicCoeff3, coefficientExpr,
    Expr.eval, BinaryOp.eval, Rat.cast_one, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, one_mul] at h0 h1 h2 h3
  apply cubic_bernstein_upper (c 0) (c 1) (c 2) (c 3) (lo : ℝ) (hi : ℝ) d U hd
  · nlinarith only [h0]
  · nlinarith only [h1]
  · nlinarith only [h2]
  · nlinarith only [h3]

theorem checkQuadratic_sound (coefficients : Fin 4 → QInterval) (c : Fin 4 → ℝ)
    (hc : BoxContains coefficients c) (lo hi U : ℚ) (d : ℝ)
    (hd : (lo : ℝ) ≤ d ∧ d ≤ (hi : ℝ))
    (h : checkQuadratic coefficients lo hi U = true) :
    quadraticValue (c 0) (c 1) (c 2) d ≤ (U : ℝ) := by
  simp only [checkQuadratic, Bool.and_eq_true] at h
  have h0 := (quadraticCoeff0 lo).checkUpper_sound coefficients c hc U h.1
  have h1 := (quadraticCoeff1 lo hi).checkUpper_sound coefficients c hc U h.2.1
  have h2 := (quadraticCoeff2 hi).checkUpper_sound coefficients c hc U h.2.2
  simp only [quadraticCoeff0, quadraticCoeff1, quadraticCoeff2, coefficientExpr,
    Expr.eval, BinaryOp.eval, Rat.cast_one, Rat.cast_zero, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, one_mul, zero_mul, add_zero] at h0 h1 h2
  apply quadratic_bernstein_upper (c 0) (c 1) (c 2) (lo : ℝ) (hi : ℝ) d U hd
  · nlinarith only [h0]
  · nlinarith only [h1]
  · nlinarith only [h2]

end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.exists_unit_affine
#print axioms SparseHalfSuite.ForestArithmetic.quadratic_bernstein_upper
#print axioms SparseHalfSuite.ForestArithmetic.cubic_bernstein_upper
#print axioms SparseHalfSuite.ForestArithmetic.checkCubic_sound
#print axioms SparseHalfSuite.ForestArithmetic.checkQuadratic_sound
