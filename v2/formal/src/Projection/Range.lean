import Bound23.SumAll
import Price.Check

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

set_option Elab.async false

open Lanes

inductive Mechanism where
  | none | fixed | affine | odd | nine | ten | reserve
deriving DecidableEq, BEq, Repr

def upper (low i : ℕ) : Mechanism :=
  if i<low then .none
  else if i<low+6 then .fixed
  else if i<low+8 then .none
  else if i<low+12 then .fixed
  else if i<low+15 then .affine else .none

def mechanism (s : Slab) (x : Lanes.Term) : Mechanism :=
  let i:=x.ident
  if x.group≠4 then .none
  else if s.support.key="Lower" then
    if 3232 ≤ i ∧ i < 3237 then .fixed else .none
  else if s.support.key="West" then
    if i<2999 then .none
    else if i<3014 then .fixed
    else if i<3027 then .affine
    else if i<3029 then .ten
    else if i<3079 then .reserve
    else if i=3079 then .affine else .none
  else if s.support.key="Central" then
    if i<35 then .none
    else if i<45 then .reserve
    else if i<50 then .nine
    else if i=50 then .ten
    else if i=51 then .odd else .none
  else if s.support.key="UpperA" then upper 1765 i
  else if s.support.key="UpperB" then upper 1441 i
  else .none

def belongs (s : Slab) (x : Lanes.Term) := decide (mechanism s x≠.none)
def tagged (m : Mechanism) (s : Slab) (x : Lanes.Term) := decide (mechanism s x=m)

theorem lengths : programs.map (fun p => (p.rows.filter (belongs p.slab)).length) =
    [5,81,17,13,13,0] := by decide +kernel

theorem fixed_lengths : programs.map (fun p => (p.rows.filter (tagged .fixed p.slab)).length) =
    [5,15,0,10,10,0] := by decide +kernel

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.lengths
#print axioms L128.Bound23.Price.Projection.fixed_lengths
