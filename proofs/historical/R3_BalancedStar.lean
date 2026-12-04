import R3_GluingHalfCross
open Lean.Grind
namespace SparseHalf.R3
variable {R : Type} [Field R] {I K : Type}
/-- A balanced Gram has zero column price at the center.
Each leaf edge is counted once; these equalities use the original masses. -/
theorem starPrice (leaves : List I) (w g : I → R) (a : R)
    (mass : total leaves w=1-a) (center : total leaves (fun i => w i*g i) = -a) :
    total leaves (fun i => a*w i*(1+g i))=a*(1-2*a) := by
  have sum (l : List I) : total l (fun i => a*w i*(1+g i)) =
      a*total l w + a*total l (fun i => w i*g i) := by
    induction l with
    | nil => simp [total];grind
    | cons i l ih => simp only [total,ih];grind
  rw [sum,mass,center];grind

theorem rowPrice (ks : List K) (vs : List I) (w : I → R) (x : K → I → R) (c : K → R)
    (center : ∀ k, total vs (fun i => w i*x k i)=0) :
    total ks (fun k => c k*total vs (fun i => w i*x k i))=0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change c k * total vs (fun i => w i*x k i) + _ = 0
    rw [center k,ih,Semiring.mul_zero,Semiring.zero_add]

open Std.Internal in
theorem stars :
    (1/4:Rat)*(1-2*(1/4))=1/8 ∧ (7/100:Rat)<1/8 ∧
    (1/6:Rat)*(1-2*(1/6))=1/9 ∧ (7/100:Rat)<1/9 ∧
    (2486/10000:Rat)≤2*(1/6)*(5/6) ∧ (2*(1/6)*(5/6):Rat)≤3197/10000 ∧
    ((1:Rat)-1-1+1=0) ∧ ((1:Rat)+1+1-1-1-1=0) := by decide
#print axioms starPrice
end SparseHalf.R3
