import Main_ForestArithmeticCentered

/-! Common computable interval data and exact real tracked centers for the
multiaxis Taylor enclosure. Untracked parameters retain their real values. -/

namespace SparseHalfSuite.ForestArithmetic

noncomputable def trackedCenter {n : ℕ} (box : Fin n → QInterval)
    (axes : List (Fin n)) (values : Fin n → ℝ) : Fin n → ℝ :=
  fun v => if v ∈ axes then ((box v).midpoint : ℝ) else values v

def centerValueBox {n : ℕ} (box : Fin n → QInterval)
    (axes : List (Fin n)) : Fin n → QInterval :=
  fun v => if v ∈ axes then QInterval.point (box v).midpoint else box v

def coordinateDeviation {n : ℕ} (box : Fin n → QInterval) (axis : Fin n) : QInterval :=
  (box axis).sub (QInterval.point (box axis).midpoint)

def taylorDeviation {n : ℕ} (box gradient : Fin n → QInterval)
    (axes : List (Fin n)) : QInterval :=
  axes.foldr (fun axis acc => ((gradient axis).mul (coordinateDeviation box axis)).add acc)
    (QInterval.point 0)

theorem trackedCenter_contains {n : ℕ} (box : Fin n → QInterval) (axes : List (Fin n))
    (values : Fin n → ℝ) (hv : BoxContains box values) :
    BoxContains box (trackedCenter box axes values) := by
  intro v
  by_cases h : v ∈ axes
  · simpa only [trackedCenter, if_pos h] using QInterval.midpoint_contains (hv v)
  · simpa only [trackedCenter, if_neg h] using hv v

theorem centerValueBox_contains {n : ℕ} (box : Fin n → QInterval) (axes : List (Fin n))
    (values : Fin n → ℝ) (hv : BoxContains box values) :
    BoxContains (centerValueBox box axes) (trackedCenter box axes values) := by
  intro v
  by_cases h : v ∈ axes
  · simpa only [centerValueBox, trackedCenter, if_pos h] using
      QInterval.point_contains (box v).midpoint
  · simpa only [centerValueBox, trackedCenter, if_neg h] using hv v

theorem trackedCenter_nil {n : ℕ} (box : Fin n → QInterval) (values : Fin n → ℝ) :
    trackedCenter box [] values = values := by
  funext v
  simp [trackedCenter]

theorem coordinateLine_self {n : ℕ} (values : Fin n → ℝ) (axis : Fin n) :
    coordinateLine values axis (values axis) = values := by
  funext v
  by_cases h : v = axis
  · subst v
    simp only [coordinateLine, Function.update_self]
  · simp only [coordinateLine, Function.update_of_ne h]

theorem trackedCenter_cons {n : ℕ} (box : Fin n → QInterval) (axis : Fin n)
    (axes : List (Fin n)) (values : Fin n → ℝ) :
    trackedCenter box (axis :: axes) values =
      trackedCenter box axes (coordinateLine values axis ((box axis).midpoint : ℝ)) := by
  funext v
  by_cases h : v = axis
  · subst v
    by_cases hm : axis ∈ axes <;> simp [trackedCenter, hm, coordinateLine]
  · by_cases hm : v ∈ axes <;> simp [trackedCenter, hm, h, coordinateLine]

theorem coordinateDeviation_contains {n : ℕ} (box : Fin n → QInterval) (axis : Fin n)
    (values : Fin n → ℝ) (hv : BoxContains box values) :
    (coordinateDeviation box axis).Contains (values axis - ((box axis).midpoint : ℝ)) :=
  QInterval.sub_contains (hv axis) (QInterval.point_contains (box axis).midpoint)

theorem taylorDeviation_nil {n : ℕ} (box gradient : Fin n → QInterval) :
    taylorDeviation box gradient [] = QInterval.point 0 := rfl

theorem taylorDeviation_cons {n : ℕ} (box gradient : Fin n → QInterval)
    (axis : Fin n) (axes : List (Fin n)) :
    taylorDeviation box gradient (axis :: axes) =
      ((gradient axis).mul (coordinateDeviation box axis)).add
        (taylorDeviation box gradient axes) := rfl


end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.trackedCenter_contains
#print axioms SparseHalfSuite.ForestArithmetic.centerValueBox_contains
#print axioms SparseHalfSuite.ForestArithmetic.trackedCenter_nil
#print axioms SparseHalfSuite.ForestArithmetic.coordinateLine_self
#print axioms SparseHalfSuite.ForestArithmetic.trackedCenter_cons
#print axioms SparseHalfSuite.ForestArithmetic.coordinateDeviation_contains
#print axioms SparseHalfSuite.ForestArithmetic.taylorDeviation_nil
#print axioms SparseHalfSuite.ForestArithmetic.taylorDeviation_cons
