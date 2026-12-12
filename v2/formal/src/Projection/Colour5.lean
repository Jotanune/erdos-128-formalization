import Projection.Swatch.see5_000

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
theorem seen5 : Colours 7 book7 palette5 0 book7.size :=
  see5_000
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.seen5
