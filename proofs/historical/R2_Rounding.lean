import R2_Gram
import Std.Internal.Rat
open Lean.Grind
namespace SparseHalf.R2
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}

private theorem scaleSum (xs : List V) (w : V → R) (a : R) :
    total xs (fun i => w i*a)=total xs w*a := by
  induction xs with
  | nil => simp [total]; grind
  | cons i l ih => simp only [total,ih]; grind

private theorem linSum (xs : List V) (w u m : V → R) (P : R) :
    total xs (fun i => w i*(u i+P*m i)) =
      total xs (fun i => w i*u i) + P*total xs (fun i => w i*m i) := by
  induction xs with
  | nil => simp [total]; grind
  | cons i l ih => simp only [total,ih]; grind

private theorem mono (xs : List V) (x y : V → R) (h : ∀ i, x i≤y i) :
    total xs x ≤ total xs y := by
  induction xs with
  | nil => exact Preorder.le_refl _
  | cons i l ih => exact sum_bounds (h _) ih

/-- Drop the positive denominator of the Regional bound on a sign field. -/
theorem signBudget (b m u P : R) (b0 : 0≤2*b) (m0 : 0≤m)
    (bound : 2*b*((1+m)*(1+m))≤u+P*m) : 2*b≤u+P*m := by
  have h := sum_bounds (sum_bounds m0 m0) (Ring.IsOrdered.mul_nonneg m0 m0)
  have k := IntModule.IsOrdered.add_le_right (1:R) h
  have k' : (1:R)≤(1+m)*(1+m) := by
    calc
      _ = 1+((0+0)+0) := by grind
      _ ≤ _ := k
      _ = _ := by grind
  apply Preorder.le_trans _ bound
  simpa only [Semiring.mul_one] using Ring.IsOrdered.mul_le_mul_of_nonneg_left k' b0

/-- Apply the usual Max-Cut bound to CUT (whose vector value is P-q/2),
then average over hyperplanes. I is the upper bound for the mean uncut cost. -/
theorem hyperplaneBudget (xs : List V) (w m u : V → R) (b P I σ : R)
    (mass : total xs w=1) (w0 : ∀ i, 0≤w i) (P0 : 0≤P)
    (regional : ∀ i, 2*b≤u i+P*m i)
    (uncut : total xs (fun i => w i*u i)≤I)
    (bias : total xs (fun i => w i*m i)≤σ) : 2*b ≤ I+P*σ := by
  have h := mono xs (fun i => w i*(2*b)) (fun i => w i*(u i+P*m i))
    (fun i => Ring.IsOrdered.mul_le_mul_of_nonneg_left (regional i) (w0 i))
  rw [scaleSum,mass,Semiring.one_mul,linSum] at h
  exact Preorder.le_trans h (sum_bounds uncut (Ring.IsOrdered.mul_le_mul_of_nonneg_left bias P0))

theorem varianceIdentity (xs : List V) (w m : V → R) (μ : R) :
    total xs (fun i => w i*((m i-μ)*(m i-μ))) =
      total xs (fun i => w i*(m i*m i))-2*μ*total xs (fun i => w i*m i) + μ*μ*total xs w := by
  induction xs with
  | nil => simp [total]; grind
  | cons i l ih => simp only [total,ih]; grind

open Std.Internal in
theorem windowRounding :
    ((1-439/500)*(3197/20000)+(439/500)*(3/50)/2+(3197/20000)/100)/2 =
      (237201/10000000:Rat) ∧ (237201/10000000:Rat)<3/125 := by decide
#print axioms hyperplaneBudget
#print axioms varianceIdentity
end SparseHalf.R2
