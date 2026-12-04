import Main_ControlExtremaInstance
open Finset R3Spectral
namespace SparseHalfSuite.ControlExtrema

structure TableRow where
  last : Nat
  n : Nat
  need : Nat
  num : Nat
  den : Nat
  units : Array Nat
  masks : Array Nat
  occupation : Array Nat
  orders : Array (List Nat)

namespace TableRow

abbrev Sites (c : TableRow) := Fin (c.last+1)
def a (c : TableRow) (i j : c.Sites) : Nat := if c.masks[i.val]!.testBit j.val then 1 else 0
def u (c : TableRow) (i : c.Sites) : Nat := c.units[i.val]!
def x (c : TableRow) (i : c.Sites) : Nat := c.occupation[i.val]!
def ordering (c : TableRow) (i : c.Sites) : List c.Sites :=
  (c.orders[i.val]!).filterMap fun j=>if h:j<c.last+1 then some ⟨j,h⟩ else none
def param (c : TableRow) : Bool := parameters c.a c.u c.x c.n c.need &&
   decide (0<c.den ∧ c.need*c.den=4*c.n^2*c.num)
def pivot (c : TableRow) (i:c.Sites) : Bool := checkedPivot c.a c.u c.ordering c.n c.need i
def accepted (c : TableRow) : Bool := c.param && decide (∀ i,c.pivot i=true)
noncomputable def betaValue (c : TableRow) : ℝ := beta (fun i j=>(c.a i j:ℝ)) (weights c.u c.n)
theorem price_from_pivots (c : TableRow) (good : c.param=true) (pivots : ∀ i,c.pivot i=true) :
    c.betaValue=(c.num:ℝ)/(c.den:ℝ) := by
  simp only [param,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨shape,den,frac⟩:=good
  have B:=exact_value c.ordering shape pivots
  have guard:=shape
  simp only [parameters,decide_eq_true_eq] at guard
  have n0 : (0:ℝ)<c.n:=by exact_mod_cast guard.2.2.2.1
  have d0 : (0:ℝ)<c.den:=by exact_mod_cast den
  change beta _ _=_
  rw [B]
  apply (div_eq_div_iff (by positivity) d0.ne').mpr
  have cut : (c.need:ℝ)*c.den=4*(c.n:ℝ)^2*c.num := by exact_mod_cast frac
  linarith only [cut]

theorem price_from_packet (c : TableRow) (good : c.accepted=true) :
    c.betaValue=(c.num:ℝ)/(c.den:ℝ) := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at good
  exact price_from_pivots c good.1 good.2
end TableRow

end SparseHalfSuite.ControlExtrema
#print axioms SparseHalfSuite.ControlExtrema.TableRow.price_from_pivots
#print axioms SparseHalfSuite.ControlExtrema.TableRow.price_from_packet
