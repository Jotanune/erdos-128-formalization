import HCVerticalCounter

namespace HybridFiniteLift.HC.Vertical

def sumRows (x : List Nat) : List Nat → List Nat
 | [] => x
 | y::ys =>
   let z := addOne x y
   z.headD 0 :: sumRows z.tail ys

theorem lower_bit (x : List Nat) (h : Nat) :
    ((x.headD 0).testBit h).toNat + 2*read x.tail h = read x h := by
  cases x <;> simp [read]

theorem sumRows_read (x y : List Nat) (h : Nat) :
    read (sumRows x y) h = read x h + read y h := by
  induction y generalizing x with
  | nil => simp [sumRows,read]
  | cons y ys ih =>
    change (((addOne x y).headD 0).testBit h).toNat + 2*read (sumRows (addOne x y).tail ys) h = _
    rw [ih]
    have low := lower_bit (addOne x y) h
    rw [integer_increment] at low
    change _ = read x h + (((y.testBit h).toNat)+2*read ys h)
    omega

theorem sumRows_all (groups : List (List Nat)) (initial : List Nat) (h : Nat) :
    read (groups.foldl sumRows initial) h = read initial h + (groups.map (fun x => read x h)).sum := by
  induction groups generalizing initial with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons,ih,sumRows_read,List.map_cons,List.sum_cons,Nat.add_assoc]

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.sumRows_all
