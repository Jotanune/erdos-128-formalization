import Bound23.Dispatch

/- A coverage check independent of the order in which the graph
inequalities are applied. Non-price terms must match no individual
selector. Each price term must match exactly one. -/
namespace L128.Bound23.Price
open Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def matchCount (s : Slab) (x : Lanes.Term) : ℕ :=
  [Direct.belongs s x, Operator.belongs s x, Ramp.belongs s x,
   Trio.belongs s x, Left.belongs s x, Cubic.belongs s x,
   Chambers.belongs s x, Restrict.belongs s x, Fork.belongs s x,
   Projection.belongs s x].count true

def unique (s : Slab) (x : Lanes.Term) : Bool :=
  x.group < 5 && matchCount s x == (if x.group=4 then 1 else 0)

def classified (p : Program) := p.rows.all (unique p.slab)


end L128.Bound23.Price
