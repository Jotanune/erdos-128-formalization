import Operator.Uses
import Curve.Main
namespace L128.Bound23.Ramp
open Price Lanes
universe u

def belongs (s : Slab) (x : Lanes.Term) : Bool :=
  x.group == 4 && decide (s.support.key = "UpperA" ∨ s.support.key = "UpperB") &&
    decide (1199 ≤ x.ident ∧ x.ident < 1441)

def Covers (s : Slab) (xs : List Lanes.Term) := Paid.{u} s (xs.filter (belongs s))

theorem Covers.append {s : Slab} {xs ys : List Lanes.Term}
    (a : Covers.{u} s xs) (b : Covers.{u} s ys) : Covers.{u} s (xs++ys) := by
  unfold Covers at *
  rw [List.filter_append]
  intro V _ G w tf hw ce hr x hx
  rcases List.mem_append.mp hx with hm|hm
  · exact a tf hw ce hr x hm
  · exact b tf hw ce hr x hm

theorem no_entries {s : Slab} {xs : List Lanes.Term}
    (h : xs.filter (belongs s) = []) : Covers.{u} s xs := by
  unfold Covers; rw [h]
  intro _ _ _ _ _ _ _ _ _ he;contradiction

end L128.Bound23.Ramp
#print axioms L128.Bound23.Ramp.Covers.append
