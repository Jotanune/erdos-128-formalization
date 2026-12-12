import Marginal.Trio
import Bound23.SumAll
import Price.Plates

namespace L128.Bound23.Price.Trio
open Erdos128 Host Universal Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def belongs (s : Slab) (x : Lanes.Term) : Bool :=
  x.group == 4 &&
    if s.support.key = "West" then decide (2996 ≤ x.ident ∧ x.ident < 2999)
    else if s.support.key = "Central" then decide (27 ≤ x.ident ∧ x.ident < 29)
    else if s.support.key = "UpperA" then decide (1771 ≤ x.ident ∧ x.ident < 1773)
    else if s.support.key = "UpperB" then decide (1447 ≤ x.ident ∧ x.ident < 1449)
    else false

theorem signed_counts : marks Atlas.page = true := by native_decide
def check (p : Program) := decide (p.slab.panel.hosts = 410 ∧ p.slab.support.lo < p.slab.support.hi) &&
    (p.rows.filter (belongs p.slab)).all (accepted p.slab)
theorem located : programs.all check = true := by decide +kernel

theorem prices {p : Program} (hp : p ∈ programs) :
    Paid.{u} p.slab (p.rows.filter (belongs p.slab)) := by
  intro V _ G w tf hw _ hr x hx
  have hh := List.all_eq_true.mp located p hp
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  exact usable tf w hh.1.1 hh.1.2 hr (signed Atlas.complete signed_counts tf hw) (hh.2 x hx)

theorem lengths : programs.map (fun p => (p.rows.filter (belongs p.slab)).length) =
    [0,3,2,2,2,0] := by decide +kernel

end L128.Bound23.Price.Trio
#print axioms L128.Bound23.Price.Trio.signed_counts
#print axioms L128.Bound23.Price.Trio.located
#print axioms L128.Bound23.Price.Trio.prices
#print axioms L128.Bound23.Price.Trio.lengths
