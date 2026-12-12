import Bound23.Dispatch
import Operator.Main
import Ramp.Main
import Cubic.Main
import Chambers.Result
import Fork.Main

namespace L128.Bound23.Price
open Erdos128 Lanes Universal Cover
universe u
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

/-- Composition along the actual selectors on the records. The projection
subtree has a separate checker for the nine- and ten-position fibres. -/
theorem with_projection (bcl : Selection.Partitions.{u}) {p : Program}
    (hp : p ∈ programs)
    (projection : Paid.{u} p.slab (p.rows.filter (Projection.belongs p.slab))) :
    Paid.{u} p.slab (p.rows.filter (fun x=>decide (4≤x.group))) :=
  dispatch hp (Direct.prices hp) (Operator.Data.prices hp)
    (Ramp.Data.prices bcl hp) (Trio.prices hp) (Left.prices hp)
    (Cubic.Data.prices bcl hp) (Chambers.prices bcl hp)
    (Restrict.prices bcl hp) (Fork.prices bcl hp) projection

end L128.Bound23.Price
#print axioms L128.Bound23.Price.with_projection
