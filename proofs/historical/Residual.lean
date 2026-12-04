import Bridge
open Lean.Grind
namespace SparseHalf
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}

/-- In an orthonormal eigenbasis off the first mode, the squared residual
majorizes (gap)^2 times the squared distance to the first eigenspace. -/
theorem residual_gap (other : List V) (c d : V → R) (gap : R) (g0 : 0 ≤ gap)
    (sep : ∀ i, gap ≤ d i) :
    gap*gap*total other (fun i => c i*c i) ≤
      total other (fun i => (d i*c i)*(d i*c i)) := by
  induction other with
  | nil => simp [total,Semiring.mul_zero,Preorder.le_refl]
  | cons i l ih =>
    have d0 := Preorder.le_trans g0 (sep i)
    have h := Preorder.le_trans (Ring.IsOrdered.mul_le_mul_of_nonneg_left (sep i) g0)
      (Ring.IsOrdered.mul_le_mul_of_nonneg_right (sep i) d0)
    have sq : 0 ≤ c i*c i := by
      cases LinearOrder.le_total 0 (c i) with
      | inl p => exact Ring.IsOrdered.mul_nonneg p p
      | inr p => exact Ring.IsOrdered.mul_nonneg_of_nonpos_of_nonpos p p
    have row := Ring.IsOrdered.mul_le_mul_of_nonneg_right h sq
    have all := sum_bounds row ih
    simp only [total]
    calc
      _ = gap*gap*(c i*c i)+gap*gap*total l (fun j => c j*c j) := by grind
      _ ≤ _ := all
      _ = _ := by grind

#print axioms residual_gap
end SparseHalf
