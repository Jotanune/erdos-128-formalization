import Main_ForestArithmeticTaylorDefinitions

/-! A real multiaxis mean-value enclosure on the whole parent box. The
generic derivative premise is discharged from actual computed derivative
expressions in the final theorem. No nuisance coordinate is frozen. -/

namespace SparseHalfSuite.ForestArithmetic

/-- One-coordinate difference from actual partial derivatives at every real
point of the PARENT box. The derivative may depend on all other parameters. -/
theorem parent_coordinate_difference_contains {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (box gradient : Fin n → QInterval) (axis : Fin n)
    (values : Fin n → ℝ) (hv : BoxContains box values)
    (hpartial : ∀ point, BoxContains box point → ∃ g : ℝ,
      (gradient axis).Contains g ∧
        HasDerivAt (fun t : ℝ => f (coordinateLine point axis t)) g (point axis)) :
    ((gradient axis).mul (coordinateDeviation box axis)).Contains
      (f values - f (coordinateLine values axis ((box axis).midpoint : ℝ))) := by
  let line : ℝ → ℝ := fun t => f (coordinateLine values axis t)
  have hAt (t : ℝ) (ht : (box axis).Contains t) :
      HasDerivAt line (deriv line t) t ∧ (gradient axis).Contains (deriv line t) := by
    obtain ⟨g, hg, hd⟩ := hpartial (coordinateLine values axis t)
      (coordinateLine_contains box values hv axis t ht)
    have hfun : (fun s : ℝ => f (coordinateLine (coordinateLine values axis t) axis s)) =
        line := by
      funext s
      exact congrArg f (coordinateLine_idempotent values axis t s)
    rw [hfun] at hd
    have hd' : HasDerivAt line g t := by
      simpa only [coordinateLine, Function.update_self] using hd
    constructor
    · rw [hd'.deriv]
      exact hd'
    · rw [hd'.deriv]
      exact hg
  have h := difference_interval_contains line (deriv line) (box axis) (gradient axis)
    (coordinateDeviation box axis) (fun t ht => (hAt t ht).1) (fun t ht => (hAt t ht).2)
    ((box axis).midpoint : ℝ) (values axis) (QInterval.midpoint_contains (hv axis))
    (hv axis) (coordinateDeviation_contains box axis values hv)
  simpa only [line, coordinateLine_self] using h

/-- The sum of signed rectangular gradient/displacement products contains
the exact difference from the tracked center. Repeated axes are permitted. -/
theorem taylor_difference_contains {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (box gradient : Fin n → QInterval)
    (axes : List (Fin n)) (values : Fin n → ℝ) (hv : BoxContains box values)
    (hpartials : ∀ axis ∈ axes, ∀ point, BoxContains box point → ∃ g : ℝ,
      (gradient axis).Contains g ∧
        HasDerivAt (fun t : ℝ => f (coordinateLine point axis t)) g (point axis)) :
    (taylorDeviation box gradient axes).Contains
      (f values - f (trackedCenter box axes values)) := by
  induction axes generalizing values with
  | nil =>
    simpa only [taylorDeviation_nil, trackedCenter_nil, sub_self, Rat.cast_zero] using
      QInterval.point_contains 0
  | cons axis axes ih =>
    let vc := coordinateLine values axis ((box axis).midpoint : ℝ)
    have hvc : BoxContains box vc := coordinateLine_contains box values hv axis _
      (QInterval.midpoint_contains (hv axis))
    have hhead : ((gradient axis).mul (coordinateDeviation box axis)).Contains
        (f values - f vc) :=
      parent_coordinate_difference_contains f box gradient axis values hv
        (hpartials axis List.mem_cons_self)
    have htail := ih vc hvc
      (fun a ha => hpartials a (List.mem_cons_of_mem axis ha))
    have hs := QInterval.add_contains hhead htail
    have hid : f values - f vc + (f vc - f (trackedCenter box axes vc)) =
        f values - f (trackedCenter box axes vc) := by ring
    rw [hid] at hs
    simpa only [taylorDeviation_cons, trackedCenter_cons, vc] using hs

/-- Generic Taylor/MVT API used by a jet clip. Its derivative hypotheses are
explicit real partial derivatives over the entire original parent box. -/
theorem taylor_contains {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (box gradient : Fin n → QInterval)
    (axes : List (Fin n)) (values : Fin n → ℝ) (hv : BoxContains box values)
    (centerRange : QInterval)
    (hcenter : centerRange.Contains (f (trackedCenter box axes values)))
    (hpartials : ∀ axis ∈ axes, ∀ point, BoxContains box point → ∃ g : ℝ,
      (gradient axis).Contains g ∧
        HasDerivAt (fun t : ℝ => f (coordinateLine point axis t)) g (point axis)) :
    (centerRange.add (taylorDeviation box gradient axes)).Contains (f values) := by
  have hs := QInterval.add_contains hcenter
    (taylor_difference_contains f box gradient axes values hv hpartials)
  have hid : f (trackedCenter box axes values) +
      (f values - f (trackedCenter box axes values)) = f values := by ring
  rwa [hid] at hs

/-- The actual expression interpreter discharges all real derivative and
center-value premises from successful computations on the SAME AST. -/
theorem Expr.taylor_contains {n : ℕ} (e : Expr n)
    (box gradient : Fin n → QInterval) (axes : List (Fin n))
    (derivatives : Fin n → Expr n) (values : Fin n → ℝ) (hv : BoxContains box values)
    (plain centerRange : QInterval) (hplain : e.enclose box = some plain)
    (hcenter : e.enclose (centerValueBox box axes) = some centerRange)
    (hdiff : ∀ axis ∈ axes, e.derivative axis = some (derivatives axis))
    (hgradient : ∀ axis ∈ axes, (derivatives axis).enclose box = some (gradient axis)) :
    (centerRange.add (taylorDeviation box gradient axes)).Contains (e.eval values) := by
  apply SparseHalfSuite.ForestArithmetic.taylor_contains e.eval box gradient axes values hv centerRange
  · exact e.enclose_sound (centerValueBox box axes) (trackedCenter box axes values)
      (centerValueBox_contains box axes values hv) hcenter
  · intro axis ha point hp
    exact ⟨(derivatives axis).eval point,
      (derivatives axis).enclose_sound box point hp (hgradient axis ha),
      e.derivative_hasDerivAt axis box point hp (hdiff axis ha) hplain⟩


end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.parent_coordinate_difference_contains
#print axioms SparseHalfSuite.ForestArithmetic.taylor_difference_contains
#print axioms SparseHalfSuite.ForestArithmetic.taylor_contains
#print axioms SparseHalfSuite.ForestArithmetic.Expr.taylor_contains
