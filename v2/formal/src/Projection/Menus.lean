import Projection.Signal

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Curve.Reserve
namespace Hinge

theorem amount_swap (f : OptionField) (e : Bool) (x y : Slot) :
    f.amount e x y=f.amount e y x := by
  unfold OptionField.amount
  cases e <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring

theorem OptionField.reversed (f : OptionField) (i j : ℕ) (e : Bool) :
    f.route i j e=f.route j i e := by
  simp only [route,ticket,amount_swap f e (f.lo.slot f i) (f.lo.slot f j),
    amount_swap f e (f.hi.slot f i) (f.hi.slot f j),
    amount_swap f e (f.lo.slot f i) (f.hi.slot f j),
    amount_swap f e (f.hi.slot f i) (f.lo.slot f j),add_comm]

/-- At fixed density guard only the first ordinate is needed. -/
def optionCost (first : Bool) (f : OptionField) : Rule := fun i j e=>
  if first then Blend.const (Blend.raise f.den
    ((f.price:ℤ)*(2*f.amount e (f.lo.slot f i) (f.lo.slot f j))))
  else f.debit i j e

def chargeList (first : Bool) : List OptionField→Rule
  | []=>fun _ _ _=>Blend.zero
  | f::fs=>fun i j e=>Blend.add (optionCost first f i j e) (chargeList first fs i j e)

theorem ordered (first : Bool) (fs : List OptionField) (i j : ℕ) (e : Bool) :
    chargeList first fs i j e=chargeList first fs j i e := by
  induction fs with
  | nil=>rfl
  | cons f fs ih=>
    simp only [chargeList,ih]
    unfold optionCost
    cases first
    · simp [OptionField.debit,weighted,f.reversed i j]
    · simp [amount_swap f e (f.lo.slot f i) (f.lo.slot f j)]

variable {r : ℕ} [Fintype V] {I : Band} {t : ℝ} {first : Bool}
theorem at_guard (h : first=true→t=0) (f : OptionField) (i j : ℕ) (e : Bool) :
    (optionCost first f i j e).eval t=(f.debit i j e).eval t := by
  cases first
  · rfl
  · rw [h rfl]
    simp [optionCost,Blend.const_eval,Blend.eval,Blend.const,OptionField.debit,
      weighted,Blend.weighted,OptionField.route,OptionField.ticket]

theorem charge_positive (bcl : Selection.Partitions.{u}) (s : Scope G w) (x : Fin r→V)
    (ht : window I t (density G w)) (h : first=true→t=0)
    {fs : List OptionField} (hv : (fs.all fun f=>f.good r I)=true) :
    0 ≤ signal G w x t (chargeList first fs) := by
  induction fs with
  | nil=>simp [signal,chargeList,Blend.zero_eval,lawMean]
  | cons f fs ih=>
    simp only [List.all_cons,Bool.and_eq_true] at hv
    simp only [signal,chargeList,Blend.add_eval,at_guard h,lawMean_add]
    exact add_nonneg (OptionField.paid bcl s x ht hv.1) (ih hv.2)
end Hinge

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Hinge.amount_swap
#print axioms L128.Bound23.Price.Projection.Hinge.OptionField.reversed
#print axioms L128.Bound23.Price.Projection.Hinge.ordered
#print axioms L128.Bound23.Price.Projection.Hinge.at_guard
#print axioms L128.Bound23.Price.Projection.Hinge.charge_positive
