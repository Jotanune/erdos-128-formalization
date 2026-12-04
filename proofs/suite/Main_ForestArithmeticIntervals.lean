import Main_ForestDirectInterval
import Mathlib.Tactic.FieldSimp

/-! Computable rational enclosures, with semantics over arbitrary real inputs.
The interval has no hidden nonemptiness premise: soundness is stated for any
real point it contains. Positive division is rejected unless its lower bound
is strictly positive. These definitions are intended for the actual checker;
they do not import the Python verifier's verdict. -/

namespace SparseHalfSuite.ForestArithmetic

structure QInterval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace QInterval

def Contains (a : QInterval) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def point (q : ℚ) : QInterval := ⟨q, q⟩
def add (a b : QInterval) : QInterval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : QInterval) : QInterval := ⟨-a.hi, -a.lo⟩
def sub (a b : QInterval) : QInterval := a.add b.neg
def mul (a b : QInterval) : QInterval :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
   max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩
def invPositive (a : QInterval) : QInterval := ⟨a.hi⁻¹, a.lo⁻¹⟩
def powNonnegative (a : QInterval) (n : ℕ) : QInterval := ⟨a.lo ^ n, a.hi ^ n⟩
def minimum (a b : QInterval) : QInterval := ⟨min a.lo b.lo, min a.hi b.hi⟩
def maximum (a b : QInterval) : QInterval := ⟨max a.lo b.lo, max a.hi b.hi⟩
def intersection (a b : QInterval) : QInterval := ⟨max a.lo b.lo, min a.hi b.hi⟩
def absBound (a : QInterval) : QInterval :=
  if 0 ≤ a.lo then a else if a.hi ≤ 0 then a.neg else ⟨0, max (-a.lo) a.hi⟩

theorem point_contains (q : ℚ) : (point q).Contains (q : ℝ) := ⟨le_rfl, le_rfl⟩

theorem contains_order {a : QInterval} {x : ℝ} (hx : a.Contains x) : a.lo ≤ a.hi :=
  Rat.cast_le.mp (hx.1.trans hx.2)

theorem add_contains {a b : QInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x + y) := by
  constructor <;> simp only [add, Rat.cast_add]
  · exact add_le_add hx.1 hy.1
  · exact add_le_add hx.2 hy.2

theorem neg_contains {a : QInterval} {x : ℝ} (hx : a.Contains x) :
    a.neg.Contains (-x) := by
  constructor <;> simp only [neg, Rat.cast_neg]
  · exact neg_le_neg hx.2
  · exact neg_le_neg hx.1

theorem sub_contains {a b : QInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.sub b).Contains (x - y) := by
  simpa only [sub, sub_eq_add_neg] using add_contains hx (neg_contains hy)

/-- A bilinear map on a rectangle is bounded above by its four corners;
all signs of the rectangle and the evaluation point are allowed. -/
theorem product_le_corners (a b c d x y U : ℝ)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hac : a * c ≤ U) (had : a * d ≤ U)
    (hbc : b * c ≤ U) (hbd : b * d ≤ U) : x * y ≤ U := by
  by_cases hxp : 0 ≤ x
  · have hxy : x * y ≤ x * d := mul_le_mul_of_nonneg_left hy.2 hxp
    by_cases hdp : 0 ≤ d
    · exact hxy.trans ((mul_le_mul_of_nonneg_right hx.2 hdp).trans hbd)
    · exact hxy.trans ((mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hdp)).trans had)
  · have hxy : x * y ≤ x * c :=
      mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hxp)
    by_cases hcp : 0 ≤ c
    · exact hxy.trans ((mul_le_mul_of_nonneg_right hx.2 hcp).trans hbc)
    · exact hxy.trans ((mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hcp)).trans hac)

theorem corners_le_product (a b c d x y L : ℝ)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hac : L ≤ a * c) (had : L ≤ a * d)
    (hbc : L ≤ b * c) (hbd : L ≤ b * d) : L ≤ x * y := by
  have h := product_le_corners a b (-d) (-c) x (-y) (-L) hx
    ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
    (by nlinarith only [had]) (by nlinarith only [hac])
    (by nlinarith only [hbd]) (by nlinarith only [hbc])
  nlinarith only [h]

theorem mul_contains {a b : QInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x * y) := by
  have lower (q : ℚ) (hq : (a.mul b).lo ≤ q) : ((a.mul b).lo : ℝ) ≤ (q : ℝ) :=
    Rat.cast_le.mpr hq
  have upper (q : ℚ) (hq : q ≤ (a.mul b).hi) : (q : ℝ) ≤ ((a.mul b).hi : ℝ) :=
    Rat.cast_le.mpr hq
  constructor
  · apply corners_le_product (a.lo : ℝ) a.hi b.lo b.hi x y _ hx hy
    · simpa only [Rat.cast_mul] using lower (a.lo * b.lo)
        ((min_le_left _ _).trans (min_le_left _ _))
    · simpa only [Rat.cast_mul] using lower (a.lo * b.hi)
        ((min_le_left _ _).trans (min_le_right _ _))
    · simpa only [Rat.cast_mul] using lower (a.hi * b.lo)
        ((min_le_right _ _).trans (min_le_left _ _))
    · simpa only [Rat.cast_mul] using lower (a.hi * b.hi)
        ((min_le_right _ _).trans (min_le_right _ _))
  · apply product_le_corners (a.lo : ℝ) a.hi b.lo b.hi x y _ hx hy
    · simpa only [Rat.cast_mul] using upper (a.lo * b.lo)
        ((le_max_left _ _).trans (le_max_left _ _))
    · simpa only [Rat.cast_mul] using upper (a.lo * b.hi)
        ((le_max_right _ _).trans (le_max_left _ _))
    · simpa only [Rat.cast_mul] using upper (a.hi * b.lo)
        ((le_max_left _ _).trans (le_max_right _ _))
    · simpa only [Rat.cast_mul] using upper (a.hi * b.hi)
        ((le_max_right _ _).trans (le_max_right _ _))

theorem invPositive_contains {a : QInterval} {x : ℝ}
    (hx : a.Contains x) (hpos : 0 < a.lo) : a.invPositive.Contains x⁻¹ := by
  have hl : (0 : ℝ) < a.lo := Rat.cast_pos.mpr hpos
  have hxp : 0 < x := hl.trans_le hx.1
  constructor <;> simp only [invPositive, Rat.cast_inv]
  · exact inv_anti₀ hxp hx.2
  · exact inv_anti₀ hl hx.1

theorem powNonnegative_contains {a : QInterval} {x : ℝ}
    (hx : a.Contains x) (hpos : 0 ≤ a.lo) (n : ℕ) :
    (a.powNonnegative n).Contains (x ^ n) := by
  have hl : (0 : ℝ) ≤ a.lo := Rat.cast_nonneg.mpr hpos
  have hxp : 0 ≤ x := hl.trans hx.1
  constructor <;> simp only [powNonnegative, Rat.cast_pow]
  · exact pow_le_pow_left₀ hl hx.1 n
  · exact pow_le_pow_left₀ hxp hx.2 n

theorem minimum_contains {a b : QInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.minimum b).Contains (min x y) := by
  constructor
  · apply le_min
    · exact (Rat.cast_le.mpr (min_le_left _ _)).trans hx.1
    · exact (Rat.cast_le.mpr (min_le_right _ _)).trans hy.1
  · rcases le_total a.hi b.hi with hab | hab
    · simpa only [minimum, min_eq_left hab] using (min_le_left x y).trans hx.2
    · simpa only [minimum, min_eq_right hab] using (min_le_right x y).trans hy.2

theorem maximum_contains {a b : QInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.maximum b).Contains (max x y) := by
  constructor
  · rcases le_total a.lo b.lo with hab | hab
    · simpa only [maximum, max_eq_right hab] using hy.1.trans (le_max_right x y)
    · simpa only [maximum, max_eq_left hab] using hx.1.trans (le_max_left x y)
  · apply max_le
    · exact hx.2.trans (Rat.cast_le.mpr (le_max_left _ _))
    · exact hy.2.trans (Rat.cast_le.mpr (le_max_right _ _))

theorem intersection_contains {a b : QInterval} {x : ℝ}
    (ha : a.Contains x) (hb : b.Contains x) : (a.intersection b).Contains x := by
  constructor
  · rcases le_total a.lo b.lo with hab | hab
    · simpa only [intersection, max_eq_right hab] using hb.1
    · simpa only [intersection, max_eq_left hab] using ha.1
  · rcases le_total a.hi b.hi with hab | hab
    · simpa only [intersection, min_eq_left hab] using ha.2
    · simpa only [intersection, min_eq_right hab] using hb.2

theorem absBound_contains {a : QInterval} {x : ℝ} (hx : a.Contains x) :
    a.absBound.Contains |x| := by
  unfold absBound
  split_ifs with hlo hhi
  · have h : (0 : ℝ) ≤ a.lo := Rat.cast_nonneg.mpr hlo
    simpa only [abs_of_nonneg (h.trans hx.1)] using hx
  · have h : (a.hi : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hhi
    simpa only [abs_of_nonpos (hx.2.trans h)] using neg_contains hx
  · constructor
    · change ((0 : ℚ) : ℝ) ≤ |x|
      rw [Rat.cast_zero]
      exact abs_nonneg x
    · apply abs_le.mpr
      constructor
      · have h : ((-a.lo : ℚ) : ℝ) ≤ ((max (-a.lo) a.hi : ℚ) : ℝ) :=
          Rat.cast_le.mpr (le_max_left (-a.lo) a.hi)
        simp only [Rat.cast_neg] at h
        change -((max (-a.lo) a.hi : ℚ) : ℝ) ≤ x
        linarith only [h, hx.1]
      · exact hx.2.trans (Rat.cast_le.mpr (le_max_right _ _))

theorem exclude_by_upper {a : QInterval} {x : ℝ}
    (hx : a.Contains x) {q : ℚ} (h : a.hi < q) : x < (q : ℝ) :=
  hx.2.trans_lt (Rat.cast_lt.mpr h)

theorem exclude_by_lower {a : QInterval} {x : ℝ}
    (hx : a.Contains x) {q : ℚ} (h : q < a.lo) : (q : ℝ) < x :=
  (Rat.cast_lt.mpr h).trans_le hx.1

end QInterval

end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.QInterval.point_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.contains_order
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.add_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.neg_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.sub_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.product_le_corners
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.corners_le_product
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.mul_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.invPositive_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.powNonnegative_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.minimum_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.maximum_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.intersection_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.absBound_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.exclude_by_upper
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.exclude_by_lower
