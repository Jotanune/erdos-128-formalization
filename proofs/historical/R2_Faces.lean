import R2_Gluing
open Lean.Grind
namespace SparseHalf.R2
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}
theorem twins (a x y common : R) (nonzero : a≠0) (hx : a*x=common) (hy : a*y=common) : x=y := by
  have inv := Field.inv_mul_cancel nonzero
  calc
    _ = (a⁻¹*a)*x := by rw [inv]; grind
    _ = a⁻¹*(a*x) := by grind
    _ = a⁻¹*(a*y) := by rw [hx,hy]
    _ = (a⁻¹*a)*y := by grind
    _ = _ := by rw [inv]; grind

def dotW (vs : List V) (w g z : V → R) := total vs fun i => w i*(g i*z i)
theorem centredPrice (vs : List V) (w g d : V → R) (μ : R) :
    dotW vs w g (fun i => d i-μ) = dotW vs w g d - μ*total vs (fun i => w i*g i) := by
  induction vs with
  | nil => simp [dotW,total]; grind
  | cons i l ih => simp only [dotW,total] at ih ⊢; grind
theorem squareForm (vs : List V) (w g z : V → R) (t : R) :
    dotW vs w (fun i => g i-t*z i) (fun i => g i-t*z i) =
    dotW vs w g g - 2*t*dotW vs w g z + t*t*dotW vs w z z := by
  induction vs with
  | nil => simp [dotW,total]; grind
  | cons i l ih => simp only [dotW,total] at ih ⊢; grind
theorem normPos (vs : List V) (w z : V → R) (hw : ∀ i, 0≤w i) : 0≤dotW vs w z z := by
  induction vs with
  | nil => exact Preorder.le_refl _
  | cons i l ih =>
    have sq : 0≤z i*z i := by
      rcases LinearOrder.le_total 0 (z i) with h|h
      · exact Ring.IsOrdered.mul_nonneg h h
      · exact Ring.IsOrdered.mul_nonneg_of_nonpos_of_nonpos h h
    simpa only [dotW,total,Semiring.zero_add] using sum_bounds (Ring.IsOrdered.mul_nonneg (hw i) sq) ih
theorem faceDiscount (vs : List V) (w g z : V → R) (hw : ∀ i, 0≤w i)
    (var : 0 < dotW vs w z z) :
    (dotW vs w g z)*(dotW vs w g z) ≤ (dotW vs w z z)*(dotW vs w g g) := by
  let v := dotW vs w z z
  let p := dotW vs w g z
  let t := p*v⁻¹
  have tv : t*v=p := by
    calc
      _ = p*(v⁻¹*v) := by unfold t; grind
      _ = _ := by rw [Field.inv_mul_cancel (Preorder.ne_of_gt var)]; grind
  have pos := normPos vs w (fun i => g i-t*z i) hw
  rw [squareForm] at pos
  have nonneg := Ring.IsOrdered.mul_nonneg (Preorder.le_of_lt var) pos
  have H := IntModule.IsOrdered.add_le_left nonneg (p*p)
  calc
    _ = 0+p*p := by unfold p; grind
    _ ≤ _ := H
    _ = _ := by
      change v*(dotW vs w g g-2*t*p+t*t*v)+p*p=v*dotW vs w g g
      calc
        _ = v*dotW vs w g g-2*(t*v)*p+(t*v)*(t*v)+p*p := by grind
        _ = _ := by rw [tv]; grind
#print axioms faceDiscount
#print axioms twins
end SparseHalf.R2
