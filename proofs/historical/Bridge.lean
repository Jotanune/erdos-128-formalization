import Foundations
import Std.Internal.Rat
open Lean.Grind
namespace SparseHalf
variable {R : Type} [Field R] {V : Type}

def degreeLinear (es : List (V × V)) (w g : V → R) :=
  edgeSum es fun i j => w i*w j*(g i+g j)
def degreeSquare (es : List (V × V)) (w g : V → R) :=
  edgeSum es fun i j => w i*w j*(g i*g i+g j*g j)

/-- Edge expansion for the Q mode centred with respect to the active probability weights. -/
theorem projection (es : List (V × V)) (w z : V → R) (m : R) :
    2*energy es (fun i => w i*(z i-m)) =
      signless es w z - degreeSquare es w z - 2*m*degreeLinear es w z +
      m*m*(2*energy es w) := by
  induction es with
  | nil => simp [energy,signless,degreeSquare,degreeLinear,edgeSum,total]; grind
  | cons e es ih =>
    simp only [energy,signless,degreeSquare,degreeLinear,edgeSum,total] at ih ⊢
    grind

theorem projected_mode (es : List (V × V)) (w z : V → R) (m q : R)
    (normEigen : signless es w z=q) (linearEigen : 2*degreeLinear es w z=q*m) :
    2*energy es (fun i => w i*(z i-m)) =
      q*(1-m*m)-degreeSquare es w z + m*m*(2*energy es w) := by
  rw [projection,normEigen]
  grind

/-- Two physical rescalings after flipping the raw field u so its mean m is nonnegative.
The common mass denominator is 2(1+m). -/
theorem repaired_rows (es : List (V × V)) (w u : V → R) (m : R) :
    let B := signless es w u + defect es w u + 4*m*energy es w
    let b := degreeLinear es w u - 2*m*energy es w
    2*energy es (fun i => w i*(1+u i)) = B+2*b ∧
    2*energy es (fun i => w i*(1+2*m-u i)) = B-(2+4*m)*b := by
  dsimp only
  induction es with
  | nil => simp [energy,signless,defect,degreeLinear,edgeSum,total]; grind
  | cons e es ih =>
    obtain ⟨il,ir⟩ := ih
    simp only [energy,signless,defect,degreeLinear,edgeSum,total] at il ir ⊢
    constructor <;> grind

theorem sum_bounds [LinearOrder R] [Ring.IsOrdered R] {a b c d : R}
    (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d :=
  Preorder.le_trans (IntModule.IsOrdered.add_le_left h c) (IntModule.IsOrdered.add_le_right b k)

theorem repair_select [LinearOrder R] [Ring.IsOrdered R] (es : List (V × V)) (w u : V → R)
    (m : R) (hm : 0 ≤ m) :
    let B := signless es w u + defect es w u + 4*m*energy es w
    2*energy es (fun i => w i*(1+u i)) ≤ B ∨
    2*energy es (fun i => w i*(1+2*m-u i)) ≤ B := by
  dsimp only
  obtain ⟨h,k⟩ := repaired_rows es w u m
  let b := degreeLinear es w u-2*m*energy es w
  have two : (0:R) ≤ 2 := by
    calc
      (0:R) = 0+0 := by grind
      _ ≤ _ := sum_bounds Ring.IsOrdered.zero_le_one Ring.IsOrdered.zero_le_one
      _ = _ := by grind
  cases LinearOrder.le_total b 0 with
  | inl hb =>
    left; rw [h]
    have hb2 := Ring.IsOrdered.mul_le_mul_of_nonneg_left hb two
    simpa [Semiring.mul_zero,Semiring.add_zero,b] using
      IntModule.IsOrdered.add_le_right (signless es w u+defect es w u+4*m*energy es w) hb2
  | inr hb =>
    right; rw [k]
    have four : (0:R) ≤ 4 := by
      calc
        (0:R) ≤ 2*2 := Ring.IsOrdered.mul_nonneg two two
        _ = _ := by grind
    have nonneg : 0 ≤ 2+4*m := by
      simpa [Semiring.zero_add] using sum_bounds two (Ring.IsOrdered.mul_nonneg four hm)
    have H := Ring.IsOrdered.mul_nonneg nonneg hb
    let B := signless es w u+defect es w u+4*m*energy es w
    have H' := IntModule.IsOrdered.add_le_left H (B-(2+4*m)*b)
    calc
      _ = 0+(B-(2+4*m)*b) := by simp [Semiring.zero_add,b,B]
      _ ≤ _ := H'
      _ = _ := by grind

/-- For clipped fields with small degree deficit and small mean, the numerator
alone already pays the target. Constants below are the rational instantiation. -/
theorem window_budget [LinearOrder R] [Ring.IsOrdered R]
    (q v rho m Q V P M : R) (hq : q ≤ Q) (hv : v ≤ V) (hp : rho ≤ P) (hm : m ≤ M)
    (m0 : 0 ≤ m) (p0 : 0 ≤ P) :
    q+v+2*rho*m ≤ Q+V+2*P*M := by
  have s := Preorder.le_trans (Ring.IsOrdered.mul_le_mul_of_nonneg_right hp m0)
    (Ring.IsOrdered.mul_le_mul_of_nonneg_left hm p0)
  have ss := sum_bounds s s
  have out := sum_bounds (sum_bounds hq hv) ss
  calc
    _ = q+v+(rho*m+rho*m) := by grind
    _ ≤ _ := out
    _ = _ := by grind

open Std.Internal in
theorem window_constants :
    ((7/50:Rat)+1/50+2*(3197/10000)*(1/20))/8 = 19197/800000 ∧
    (19197/800000:Rat)<3/125 := by decide

#print axioms projected_mode
#print axioms repair_select
#print axioms window_budget
end SparseHalf
