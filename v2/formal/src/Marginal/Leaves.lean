import Marginal.Left
import Bound23.SumAll
import Price.Bank

namespace L128.Bound23.Price.Left
open Erdos128 Host Universal Lanes BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def belongs (s : Slab) (x : Lanes.Term) : Bool :=
  x.group == 4 &&
    if s.support.key = "Central" then decide (24 ≤ x.ident ∧ x.ident < 27)
    else if s.support.key = "UpperA" then decide (1441 ≤ x.ident ∧ x.ident < 1445)
    else false

def make (id slot : ℕ) : Card :=
  ⟨id,⟨slot,⟨1562500000,-24147660000,1313406250,-607628108880,0,0,0,0⟩⟩,
    1562500000,2880001782426240⟩
def cards := [make 2973 2,make 3203 237]
def check (p : Program) := decide (p.slab.panel.hosts = 410 ∧ p.slab.support.lo < p.slab.support.hi) &&
    (p.rows.filter (belongs p.slab)).all (valid layout measurements cards p.slab)

theorem located : programs.all check = true := by native_decide
theorem prices {p : Program} (hp : p ∈ programs) :
    Paid.{u} p.slab (p.rows.filter (belongs p.slab)) := by
  intro V _ G w tf hw ce hr x hx
  have hh := List.all_eq_true.mp located p hp
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  exact usable checked hh.1.1 hh.1.2 (hh.2 x hx) tf hw ce hr

theorem lengths : programs.map (fun p => (p.rows.filter (belongs p.slab)).length) =
    [0,0,3,4,0,0] := by decide +kernel

end L128.Bound23.Price.Left
#print axioms L128.Bound23.Price.Left.located
#print axioms L128.Bound23.Price.Left.prices
#print axioms L128.Bound23.Price.Left.lengths
