import Main_ForestArithmeticDerivatives
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Centered enclosures justified by actual derivatives and the real mean
value theorem. Coordinates absent from the supplied list remain arbitrary
within their original intervals; this includes untracked nuisance parameters.
No derivative or numeric output is imported as an assertion. -/

open Set

namespace SparseHalfSuite.ForestArithmetic

theorem exists_interval_slope (f df : ℝ → ℝ) (domain gradient : QInterval)
    (hderiv : ∀ t, domain.Contains t → HasDerivAt f (df t) t)
    (hgrad : ∀ t, domain.Contains t → gradient.Contains (df t))
    (a b : ℝ) (ha : domain.Contains a) (hb : domain.Contains b) :
    ∃ s : ℝ, gradient.Contains s ∧ f b - f a = s * (b - a) := by
  have hstep (u v : ℝ) (hu : domain.Contains u) (hv : domain.Contains v) (huv : u < v) :
      ∃ s : ℝ, gradient.Contains s ∧ f v - f u = s * (v - u) := by
    have hsub : ∀ t ∈ Icc u v, domain.Contains t := by
      intro t ht
      exact ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
    have hcont : ContinuousOn f (Icc u v) := by
      intro t ht
      exact (hderiv t (hsub t ht)).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Ioo u v, HasDerivAt f (df t) t := by
      intro t ht
      exact hderiv t (hsub t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f df huv hcont hd
    refine ⟨df c, hgrad c (hsub c ⟨hc.1.le, hc.2.le⟩), ?_⟩
    exact ((eq_div_iff (ne_of_gt (sub_pos.mpr huv))).mp hs).symm
  by_cases heq : a = b
  · subst b
    exact ⟨df a, hgrad a ha, by ring⟩
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · exact hstep a b ha hb hlt
    · obtain ⟨s, hs, he⟩ := hstep b a hb ha hgt
      exact ⟨s, hs, by nlinarith only [he]⟩

/-- A signed derivative interval can be multiplied by a signed displacement;
negative numerators/displacements do not select the wrong endpoint. -/
theorem difference_interval_contains (f df : ℝ → ℝ) (domain gradient displacement : QInterval)
    (hderiv : ∀ t, domain.Contains t → HasDerivAt f (df t) t)
    (hgrad : ∀ t, domain.Contains t → gradient.Contains (df t))
    (a b : ℝ) (ha : domain.Contains a) (hb : domain.Contains b)
    (hdelta : displacement.Contains (b - a)) :
    (gradient.mul displacement).Contains (f b - f a) := by
  obtain ⟨s, hs, he⟩ := exists_interval_slope f df domain gradient hderiv hgrad a b ha hb
  rw [he]
  exact QInterval.mul_contains hs hdelta

def QInterval.midpoint (a : QInterval) : ℚ := (a.lo + a.hi) / 2

theorem QInterval.midpoint_contains {a : QInterval} {x : ℝ} (hx : a.Contains x) :
    a.Contains (a.midpoint : ℝ) := by
  have h : (a.lo : ℝ) ≤ (a.hi : ℝ) := hx.1.trans hx.2
  constructor <;> simp only [midpoint, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] <;> linarith

def centerAxis {n : ℕ} (box : Fin n → QInterval) (axis : Fin n) : Fin n → QInterval :=
  fun v => if v = axis then QInterval.point (box axis).midpoint else box v

theorem centerAxis_contains {n : ℕ} (box : Fin n → QInterval) (axis : Fin n)
    (values : Fin n → ℝ) (hv : BoxContains box values) :
    BoxContains (centerAxis box axis)
      (coordinateLine values axis ((box axis).midpoint : ℝ)) := by
  intro v
  by_cases he : v = axis
  · subst v
    simpa only [centerAxis, if_pos rfl, coordinateLine, Function.update_self] using
      QInterval.point_contains (box axis).midpoint
  · simpa only [centerAxis, if_neg he, coordinateLine, Function.update_of_ne he] using hv v

theorem coordinateLine_idempotent {n : ℕ} (values : Fin n → ℝ) (axis : Fin n) (s t : ℝ) :
    coordinateLine (coordinateLine values axis s) axis t = coordinateLine values axis t := by
  funext v
  by_cases he : v = axis
  · subst v
    simp only [coordinateLine, Function.update_self]
  · simp only [coordinateLine, Function.update_of_ne he]

/-- Difference between an arbitrary real site and its one-coordinate center,
using the derivative expression's computed enclosure on the whole parent. -/
theorem Expr.centered_difference_contains {n : ℕ} (e : Expr n) (axis : Fin n)
    (box : Fin n → QInterval) (values : Fin n → ℝ) (hv : BoxContains box values)
    {de : Expr n} {valueRange gradient : QInterval}
    (hdiff : e.derivative axis = some de) (hvalue : e.enclose box = some valueRange)
    (hgradient : de.enclose box = some gradient) :
    (gradient.mul ((box axis).sub (QInterval.point (box axis).midpoint))).Contains
      (e.eval values - e.eval (coordinateLine values axis ((box axis).midpoint : ℝ))) := by
  let f : ℝ → ℝ := fun t => e.eval (coordinateLine values axis t)
  let df : ℝ → ℝ := fun t => de.eval (coordinateLine values axis t)
  have hderiv : ∀ t, (box axis).Contains t → HasDerivAt f (df t) t := by
    intro t ht
    have h := e.derivative_hasDerivAt axis box (coordinateLine values axis t)
      (coordinateLine_contains box values hv axis t ht) hdiff hvalue
    have hfun : (fun s : ℝ => e.eval
        (coordinateLine (coordinateLine values axis t) axis s)) = f := by
      funext s
      exact congrArg e.eval (coordinateLine_idempotent values axis t s)
    rw [hfun] at h
    simpa only [df, coordinateLine, Function.update_self] using h
  have hgrad : ∀ t, (box axis).Contains t → gradient.Contains (df t) := by
    intro t ht
    exact de.enclose_sound box (coordinateLine values axis t)
      (coordinateLine_contains box values hv axis t ht) hgradient
  have hdelta := QInterval.sub_contains (hv axis) (QInterval.point_contains (box axis).midpoint)
  have hs := difference_interval_contains f df (box axis) gradient
    ((box axis).sub (QInterval.point (box axis).midpoint)) hderiv hgrad
    ((box axis).midpoint : ℝ) (values axis) (QInterval.midpoint_contains (hv axis)) (hv axis) hdelta
  simpa only [f, Expr.eval_coordinateLine_at] using hs

/-- Center a finite list of tracked coordinates. At every step the ordinary
enclosure and the centered one are intersected for the SAME real evaluation.
Repeated axes are allowed and merely have zero displacement once centered. -/
def Expr.encloseCentered {n : ℕ} (e : Expr n) :
    (Fin n → QInterval) → List (Fin n) → Option QInterval
  | box, [] => e.enclose box
  | box, axis :: axes => do
    let plain ← e.enclose box
    let de ← e.derivative axis
    let gradient ← de.enclose box
    let centered ← e.encloseCentered (centerAxis box axis) axes
    return plain.intersection
      (centered.add (gradient.mul ((box axis).sub (QInterval.point (box axis).midpoint))))

theorem Expr.encloseCentered_sound {n : ℕ} (e : Expr n) (axes : List (Fin n))
    (box : Fin n → QInterval) (values : Fin n → ℝ) (hv : BoxContains box values)
    {out : QInterval} (h : e.encloseCentered box axes = some out) :
    out.Contains (e.eval values) := by
  induction axes generalizing box values out with
  | nil => exact e.enclose_sound box values hv h
  | cons axis axes ih =>
    cases hp : e.enclose box with
    | none => simp [encloseCentered, hp] at h
    | some plain =>
      cases hd : e.derivative axis with
      | none => simp [encloseCentered, hp, hd] at h
      | some de =>
        cases hg : de.enclose box with
        | none => simp [encloseCentered, hp, hd, hg] at h
        | some gradient =>
          cases hc : e.encloseCentered (centerAxis box axis) axes with
          | none => simp [encloseCentered, hp, hd, hg, hc] at h
          | some centered =>
            simp [encloseCentered, hp, hd, hg, hc] at h
            subst out
            have hplain := e.enclose_sound box values hv hp
            have hcenter := ih (centerAxis box axis)
              (coordinateLine values axis ((box axis).midpoint : ℝ))
              (centerAxis_contains box axis values hv) hc
            have hdiff := e.centered_difference_contains axis box values hv hd hp hg
            apply QInterval.intersection_contains hplain
            have hs := QInterval.add_contains hcenter hdiff
            have hid : e.eval (coordinateLine values axis ((box axis).midpoint : ℝ)) +
                (e.eval values -
                  e.eval (coordinateLine values axis ((box axis).midpoint : ℝ))) =
                e.eval values := by ring
            rw [hid] at hs
            exact hs

end SparseHalfSuite.ForestArithmetic

#print axioms SparseHalfSuite.ForestArithmetic.exists_interval_slope
#print axioms SparseHalfSuite.ForestArithmetic.difference_interval_contains
#print axioms SparseHalfSuite.ForestArithmetic.QInterval.midpoint_contains
#print axioms SparseHalfSuite.ForestArithmetic.centerAxis_contains
#print axioms SparseHalfSuite.ForestArithmetic.coordinateLine_idempotent
#print axioms SparseHalfSuite.ForestArithmetic.Expr.centered_difference_contains
#print axioms SparseHalfSuite.ForestArithmetic.Expr.encloseCentered_sound
