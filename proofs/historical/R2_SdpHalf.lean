import R2_Gram
import Complement
open Lean.Grind
namespace SparseHalf.R2
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}
/-- A feasible Gram lift of the half and its complement costs twice their
energy sum. A bound on the degree imbalance gives a lower bound for every half. -/
theorem sdpLowerHalf (es : List (V × V)) (w f : V → R) (q L : R)
    (primal : q≤2*(energy es f+energy es (fun i => w i-f i)))
    (imb : -L≤imbalance es w f) : q≤4*energy es f+2*L := by
  rw [complementary] at primal
  have H := sum_bounds imb imb
  have H' := IntModule.IsOrdered.add_le_left H (4*energy es f+2*L-2*imbalance es w f)
  apply Preorder.le_trans primal
  calc
    _ = (-L+ -L)+(4*energy es f+2*L-2*imbalance es w f) := by grind
    _ ≤ _ := H'
    _ = _ := by grind
#print axioms sdpLowerHalf
end SparseHalf.R2
