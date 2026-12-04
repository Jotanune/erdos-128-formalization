import Main_ForestArithmeticTaylorDefinitions

open scoped Classical

namespace SparseHalfSuite.ForestArithmetic

structure JetData (n : ℕ) where
  valueInterval : QInterval
  centerInterval : QInterval
  gradient : Fin n → QInterval
  deriving Repr

/-- All semantic facts refer to the same function, box, tracked coordinates
and nuisance values. No external derivative is a field of the data. -/
structure JetSound {n : ℕ} (box : Fin n → QInterval) (axes : List (Fin n))
    (f : (Fin n → ℝ) → ℝ) (jet : JetData n) : Prop where
  value_contains : ∀ values, BoxContains box values → jet.valueInterval.Contains (f values)
  center_contains : ∀ values, BoxContains box values →
    jet.centerInterval.Contains (f (trackedCenter box axes values))
  derivative_contains : ∀ axis, axis ∈ axes → ∀ values, BoxContains box values →
    ∃ g : ℝ, (jet.gradient axis).Contains g ∧
      HasDerivAt (fun t : ℝ => f (coordinateLine values axis t)) g (values axis)

namespace JetData

def constant {n : ℕ} (q : ℚ) : JetData n :=
  ⟨QInterval.point q, QInterval.point q, fun _ => QInterval.point 0⟩

def variableJet {n : ℕ} (box : Fin n → QInterval) (axes : List (Fin n)) (v : Fin n) : JetData n :=
  ⟨box v, centerValueBox box axes v, fun axis => QInterval.point (if v = axis then 1 else 0)⟩

def neg {n : ℕ} (a : JetData n) : JetData n :=
  ⟨a.valueInterval.neg, a.centerInterval.neg, fun axis => (a.gradient axis).neg⟩

def add {n : ℕ} (a b : JetData n) : JetData n :=
  ⟨a.valueInterval.add b.valueInterval, a.centerInterval.add b.centerInterval,
    fun axis => (a.gradient axis).add (b.gradient axis)⟩

def mul {n : ℕ} (a b : JetData n) : JetData n :=
  ⟨a.valueInterval.mul b.valueInterval, a.centerInterval.mul b.centerInterval,
    fun axis => ((a.gradient axis).mul b.valueInterval).add
      (a.valueInterval.mul (b.gradient axis))⟩

/-- The gradient is the C4 expression a'/b - (a*b')/b^2, retaining each
child's current (already clipped) value interval. Soundness requires both guards. -/
def divPositive {n : ℕ} (a b : JetData n) : JetData n :=
  ⟨a.valueInterval.mul b.valueInterval.invPositive,
    a.centerInterval.mul b.centerInterval.invPositive,
    fun axis => ((a.gradient axis).mul b.valueInterval.invPositive).sub
      ((a.valueInterval.mul (b.gradient axis)).mul
        (b.valueInterval.powNonnegative 2).invPositive)⟩

def powNonnegative {n : ℕ} (a : JetData n) : ℕ → JetData n
  | 0 => constant 1
  | k + 1 =>
    ⟨a.valueInterval.powNonnegative (k + 1), a.centerInterval.powNonnegative (k + 1),
      fun axis => ((QInterval.point ((k + 1 : ℕ) : ℚ)).mul
        (a.valueInterval.powNonnegative k)).mul (a.gradient axis)⟩

end JetData

namespace JetSound

variable {n : ℕ} {box : Fin n → QInterval} {axes : List (Fin n)}
  {f g : (Fin n → ℝ) → ℝ} {a b : JetData n}

theorem constant (box : Fin n → QInterval) (axes : List (Fin n)) (q : ℚ) :
    JetSound box axes (fun _ => (q : ℝ)) (JetData.constant q) := by
  refine ⟨fun _ _ => QInterval.point_contains q, fun _ _ => QInterval.point_contains q, ?_⟩
  intro axis _ values _
  refine ⟨0, ?_, hasDerivAt_const (values axis) (q : ℝ)⟩
  simpa only [JetData.constant, Rat.cast_zero] using QInterval.point_contains (0 : ℚ)

theorem variableJet (box : Fin n → QInterval) (axes : List (Fin n)) (v : Fin n) :
    JetSound box axes (fun values => values v) (JetData.variableJet box axes v) := by
  refine ⟨fun values hv => hv v, fun values hv => centerValueBox_contains box axes values hv v, ?_⟩
  intro axis _ values _
  by_cases he : v = axis
  · subst v
    refine ⟨1, ?_, ?_⟩
    · simpa only [JetData.variableJet, if_pos rfl, Rat.cast_one] using QInterval.point_contains (1 : ℚ)
    · simpa only [coordinateLine, Function.update_self] using
        (hasDerivAt_id' (values axis) : HasDerivAt (fun t : ℝ => t) 1 (values axis))
  · refine ⟨0, ?_, ?_⟩
    · simpa only [JetData.variableJet, if_neg he, Rat.cast_zero] using QInterval.point_contains (0 : ℚ)
    · simpa only [coordinateLine, Function.update_of_ne he] using
        hasDerivAt_const (values axis) (values v)

theorem neg (ha : JetSound box axes f a) :
    JetSound box axes (fun values => -f values) a.neg := by
  refine ⟨fun values hv => QInterval.neg_contains (ha.value_contains values hv),
    fun values hv => QInterval.neg_contains (ha.center_contains values hv), ?_⟩
  intro axis haxis values hv
  obtain ⟨df, hdf, hd⟩ := ha.derivative_contains axis haxis values hv
  exact ⟨-df, QInterval.neg_contains hdf, hd.neg⟩

theorem add (ha : JetSound box axes f a) (hb : JetSound box axes g b) :
    JetSound box axes (fun values => f values + g values) (a.add b) := by
  refine ⟨fun values hv => QInterval.add_contains (ha.value_contains values hv) (hb.value_contains values hv),
    fun values hv => QInterval.add_contains (ha.center_contains values hv) (hb.center_contains values hv), ?_⟩
  intro axis haxis values hv
  obtain ⟨df, hdf, hfd⟩ := ha.derivative_contains axis haxis values hv
  obtain ⟨dg, hdg, hgd⟩ := hb.derivative_contains axis haxis values hv
  exact ⟨df + dg, QInterval.add_contains hdf hdg, hfd.add hgd⟩

theorem mul (ha : JetSound box axes f a) (hb : JetSound box axes g b) :
    JetSound box axes (fun values => f values * g values) (a.mul b) := by
  refine ⟨fun values hv => QInterval.mul_contains (ha.value_contains values hv) (hb.value_contains values hv),
    fun values hv => QInterval.mul_contains (ha.center_contains values hv) (hb.center_contains values hv), ?_⟩
  intro axis haxis values hv
  obtain ⟨df, hdf, hfd⟩ := ha.derivative_contains axis haxis values hv
  obtain ⟨dg, hdg, hgd⟩ := hb.derivative_contains axis haxis values hv
  refine ⟨df * g values + f values * dg,
    QInterval.add_contains (QInterval.mul_contains hdf (hb.value_contains values hv))
      (QInterval.mul_contains (ha.value_contains values hv) hdg), ?_⟩
  simpa only [coordinateLine_self] using hfd.mul hgd

theorem divPositive (ha : JetSound box axes f a) (hb : JetSound box axes g b)
    (hvalue : 0 < b.valueInterval.lo) (hcenter : 0 < b.centerInterval.lo) :
    JetSound box axes (fun values => f values / g values) (a.divPositive b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro values hv
    simpa only [div_eq_mul_inv] using QInterval.mul_contains (ha.value_contains values hv)
      (QInterval.invPositive_contains (hb.value_contains values hv) hvalue)
  · intro values hv
    simpa only [div_eq_mul_inv] using QInterval.mul_contains (ha.center_contains values hv)
      (QInterval.invPositive_contains (hb.center_contains values hv) hcenter)
  · intro axis haxis values hv
    obtain ⟨df, hdf, hfd⟩ := ha.derivative_contains axis haxis values hv
    obtain ⟨dg, hdg, hgd⟩ := hb.derivative_contains axis haxis values hv
    have hgv := hb.value_contains values hv
    have hgpos : 0 < g values := (Rat.cast_pos.mpr hvalue).trans_le hgv.1
    have hfirst := QInterval.mul_contains hdf (QInterval.invPositive_contains hgv hvalue)
    have hpow := QInterval.powNonnegative_contains hgv hvalue.le 2
    have hpowpos : 0 < (b.valueInterval.powNonnegative 2).lo := pow_pos hvalue 2
    have hsecond := QInterval.mul_contains
      (QInterval.mul_contains (ha.value_contains values hv) hdg)
      (QInterval.invPositive_contains hpow hpowpos)
    have hgrad : ((a.divPositive b).gradient axis).Contains
        (df / g values - (f values * dg) / (g values) ^ 2) := by
      simpa only [JetData.divPositive, div_eq_mul_inv] using QInterval.sub_contains hfirst hsecond
    have hid : (df * g values - f values * dg) / (g values) ^ 2 =
        df / g values - (f values * dg) / (g values) ^ 2 := by
      field_simp [ne_of_gt hgpos]
      ring
    refine ⟨df / g values - (f values * dg) / (g values) ^ 2, hgrad, ?_⟩
    have hd := hfd.div hgd (by simpa only [coordinateLine_self] using ne_of_gt hgpos)
    simpa only [coordinateLine_self, hid] using hd

theorem powNonnegative (ha : JetSound box axes f a)
    (hvalue : 0 ≤ a.valueInterval.lo) (hcenter : 0 ≤ a.centerInterval.lo) (k : ℕ) :
    JetSound box axes (fun values => (f values) ^ k) (a.powNonnegative k) := by
  cases k with
  | zero => simpa only [JetData.powNonnegative, pow_zero, Rat.cast_one] using constant box axes (1 : ℚ)
  | succ k =>
    refine ⟨fun values hv => QInterval.powNonnegative_contains (ha.value_contains values hv) hvalue (k + 1),
      fun values hv => QInterval.powNonnegative_contains (ha.center_contains values hv) hcenter (k + 1), ?_⟩
    intro axis haxis values hv
    obtain ⟨df, hdf, hfd⟩ := ha.derivative_contains axis haxis values hv
    have hcoeff : (QInterval.point ((k + 1 : ℕ) : ℚ)).Contains ((k + 1 : ℕ) : ℝ) := by
      simpa only [Rat.cast_natCast] using QInterval.point_contains ((k + 1 : ℕ) : ℚ)
    refine ⟨((k + 1 : ℕ) : ℝ) * (f values) ^ k * df,
      QInterval.mul_contains
        (QInterval.mul_contains hcoeff
          (QInterval.powNonnegative_contains (ha.value_contains values hv) hvalue k)) hdf, ?_⟩
    simpa only [coordinateLine_self, Nat.add_sub_cancel] using hfd.pow (k + 1)

end JetSound


end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.JetSound.constant
#print axioms SparseHalfSuite.ForestArithmetic.JetSound.variableJet
#print axioms SparseHalfSuite.ForestArithmetic.JetSound.neg
#print axioms SparseHalfSuite.ForestArithmetic.JetSound.add
#print axioms SparseHalfSuite.ForestArithmetic.JetSound.mul
#print axioms SparseHalfSuite.ForestArithmetic.JetSound.divPositive
#print axioms SparseHalfSuite.ForestArithmetic.JetSound.powNonnegative
