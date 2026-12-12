import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rational Bernstein certificates, including endpoints. An entry at position
i is the ordinary Bernstein coefficient multiplied by choose(n,i).
The polynomial identity is checked by Lean independently of the proposer. -/
namespace L128.Bernstein

noncomputable def eval (t : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: cs => c * (1 - t) ^ cs.length + t * eval t cs

def check (xs : List ℚ) : Bool := xs.all fun c => decide (0 ≤ c)
def checkPos (xs : List ℚ) : Bool := xs.all fun c => decide (0 < c)

theorem sound {xs : List ℚ} (h : check xs = true) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ eval t xs := by
  induction xs with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [check, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast h.1
    rw [eval]
    exact add_nonneg (mul_nonneg hc (pow_nonneg (sub_nonneg.mpr hu) _))
      (mul_nonneg hl (ih h.2))

theorem soundPos {xs : List ℚ} (hne : xs ≠ []) (h : checkPos xs = true)
    {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) : 0 < eval t xs := by
  induction xs with
  | nil => contradiction
  | cons c cs ih =>
    simp only [checkPos, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (0 : ℝ) < c := by exact_mod_cast h.1
    rw [eval]
    by_cases hz : cs = []
    · simp [hz, eval, hc]
    have hr := ih hz h.2
    rcases lt_or_eq_of_le hu with ht|ht
    · exact add_pos_of_pos_of_nonneg (mul_pos hc (pow_pos (sub_pos.mpr ht) _))
        (mul_nonneg hl hr.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (pow_nonneg (sub_nonneg.mpr hu) _))
        (mul_pos (by linarith) hr)

theorem certify {x : ℝ} (xs : List ℚ) (h : check xs = true) {t : ℝ} (hl : 0 ≤ t)
    (hu : t ≤ 1) (identity : x = eval t xs) : 0 ≤ x :=
  identity.symm ▸ sound h hl hu

theorem certifyPos {x : ℝ} (xs : List ℚ) (hne : xs ≠ []) (h : checkPos xs = true)
    {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) (identity : x = eval t xs) : 0 < x :=
  identity.symm ▸ soundPos hne h hl hu

end L128.Bernstein
