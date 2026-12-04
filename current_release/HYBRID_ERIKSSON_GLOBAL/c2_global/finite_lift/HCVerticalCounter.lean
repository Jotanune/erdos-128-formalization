import HCSixCore

namespace HybridFiniteLift.HC.Vertical

def read : List Nat → Nat → Nat
 | [], _ => 0
 | x::xs, h => (x.testBit h).toNat+2*read xs h

def addOne : List Nat → Nat → List Nat
 | [], c => if c=0 then [] else [c]
 | x::xs,c => if c=0 then x::xs else (x ^^^ c)::addOne xs (x &&& c)

theorem integer_increment (xs : List Nat) (c h : Nat) :
    read (addOne xs c) h = read xs h + (c.testBit h).toNat := by
  induction xs generalizing c with
  | nil =>
    by_cases hz : c=0 <;> simp [addOne,read,hz]
  | cons x xs ih =>
    by_cases hz : c=0
    · simp [addOne,hz]
    · simp only [addOne,hz,if_false,read,ih,Nat.testBit_xor,Nat.testBit_and]
      cases he : x.testBit h <;> cases hc : c.testBit h <;> simp <;> omega

theorem hits_exact (events start : List Nat) (h : Nat) :
    read (events.foldl addOne start) h = read start h + (events.map (fun x => (x.testBit h).toNat)).sum := by
  induction events generalizing start with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,integer_increment,List.map_cons,List.sum_cons,Nat.add_assoc]

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.hits_exact
