import Chambers.Portfolio

/-! The table is bilinear. Fix the first pair and add coefficients that
multiply the same feature of the second pair. This optimization is proved
extensionally equal to the full evaluation of every original term. -/
namespace L128.Bound23.Price.Chambers
open Erdos128 Host
set_option maxHeartbeats 1500000

deriving instance DecidableEq for Atom

structure Offer where
  key : Atom
  l : ℤ
  r : ℤ

def Offer.atSide (o : Offer) (b : Bool) : ℤ := if b then o.r else o.l

def Offer.add (o : Offer) : List Offer → List Offer
  | [] => [o]
  | y::ys => if o.key = y.key then ⟨y.key,o.l+y.l,o.r+y.r⟩::ys else y::o.add ys

def fold (s : Shape) (u : Pair) : List Term → List Offer
  | [] => []
  | r::rs =>
    let w := feature s u r.a
    (Offer.mk r.b (r.l*w) (r.h*w)).add (fold s u rs)

def quoteSum (s : Shape) (v : Pair) (b : Bool) (rs : List Offer) :=
  (rs.map fun y => y.atSide b * feature s v y.key).sum

theorem quoteSum_add (s : Shape) (v : Pair) (b : Bool) (o : Offer) (rs : List Offer) :
    quoteSum s v b (o.add rs) =
    o.atSide b * feature s v o.key + quoteSum s v b rs := by
  induction rs with
  | nil => simp [Offer.add,quoteSum]
  | cons y ys ih =>
    rw [Offer.add]
    split
    next he =>
      rw [he]
      cases b <;> simp [quoteSum,Offer.atSide,add_mul,add_assoc]
    · simp only [quoteSum,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih,add_left_comm]

theorem quoteSum_fold (f : Ticket) (u v : Pair) (b : Bool) :
    quoteSum f.shape v b (fold f.shape u f.table) = f.base u v b := by
  unfold Ticket.base
  induction f.table with
  | nil => simp [fold,quoteSum]
  | cons y ys ih =>
    rw [fold,quoteSum_add,List.map_cons,List.sum_cons,ih]
    cases b <;> rfl

def expand (f : Ticket) (v : Pair) (rs : List Offer) : Price3 :=
  let X := quoteSum f.shape v false rs
  let Y := quoteSum f.shape v true rs
  ⟨2*f.left*X, f.right*X+f.left*Y, 2*f.right*Y⟩

def quick (f : Ticket) : Hot :=
  ⟨f.shape, Array.ofFn fun i : Fin f.shape.width =>
    let ys := fold f.shape (f.shape.unlabel i) f.table
    Array.ofFn fun j : Fin f.shape.width => expand f (f.shape.unlabel j) ys⟩

theorem quick_eq (f : Ticket) : quick f = f.cook := by
  simp only [quick,Ticket.cook,expand,quoteSum_fold,Ticket.eval]

def rapid (s : Sheet) (b : Bool) (ts : ℕ → Ticket) (c : Array ℕ) (xs : List Lanes.Term)
    (l h : ℕ) : Bool :=
  each (h-l) fun j =>
    let i := l+j
    check s b (ordinal xs i) (quick (ts i)) (c[i]?.getD 0)

theorem rapid_ok {s : Sheet} {b : Bool} {ts : ℕ → Ticket} {c : Array ℕ}
    {xs : List Lanes.Term} {l h : ℕ} (hh : rapid s b ts c xs l h = true) :
    Accounts s b ts c xs l h := by
  apply certify
  simpa only [rapid,quick_eq,conforms] using hh

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.quick_eq
#print axioms L128.Bound23.Price.Chambers.rapid_ok
