import Physical
import Std.Internal.Rat
open Lean.Grind
namespace SparseHalf
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R]

/-- Monotonic endpoint majorant for the numerator divided by (1+m)^2. -/
theorem endpoint_budget (A B C M m : R) (h : m ≤ M) (c0 : 0 ≤ C)
    (margin : C*(2+M+M) ≤ B) (edge : A+B*M=C*(1+M)*(1+M)) :
    A+B*m ≤ C*(1+m)*(1+m) := by
  have H := IntModule.IsOrdered.add_le_left h (-m)
  have f : 0 ≤ M-m := by
    calc
      (0:R) = m+ -m := by grind
      _ ≤ _ := H
      _ = _ := by grind
  have j := Ring.IsOrdered.mul_le_mul_of_nonneg_left
    (IntModule.IsOrdered.add_le_right (2+M) h) c0
  have k := Preorder.le_trans j margin
  have H₂ := IntModule.IsOrdered.add_le_left k (-(C*(2+M+m)))
  have g : 0 ≤ B-C*(2+M+m) := by
    calc
      (0:R) = C*(2+M+m)+ -(C*(2+M+m)) := by grind
      _ ≤ _ := H₂
      _ = _ := by grind
  have result := IntModule.IsOrdered.add_le_left (Ring.IsOrdered.mul_nonneg f g) (A+B*m)
  calc
    _ = 0+(A+B*m) := by grind
    _ ≤ _ := result
    _ = _ := by grind

open Std.Internal
theorem sharper_constants :
    ((7/50:Rat)+1/50+2*(3197/10000)*(1/20))/(8*(1+1/20)*(1+1/20))=2133/98000 ∧
    8*(2133/98000:Rat)*(2+1/20+1/20) ≤ 2*(3197/10000) ∧
    (2133/98000:Rat)<11/500 ∧
    ((15/94:Rat)+1/50+2*(3197/10000)*(1/20))/(8*(1+1/20)*(1+1/20))<3/125 ∧
    8*(3/125:Rat)*(2+1/20+1/20) ≤ 2*(3197/10000) := by decide

/-- At the winners' isolated vertex (capacity 1/23), even filling it leaves
21/46 mass on a core of mass 22/23. All core occupancies are equal. -/
theorem annealed_clip_constants :
    (((1/2:Rat)-1/23)/(22/23))=21/44 ∧
    (111/529:Rat)*(21/44)*(21/44)=48951/1024144 ∧
    (48951/1024144:Rat)>3/125 := by decide

#print axioms endpoint_budget
end SparseHalf
