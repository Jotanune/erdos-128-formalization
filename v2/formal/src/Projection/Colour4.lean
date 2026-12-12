import Projection.Swatch.see4_000
import Projection.Swatch.see4_075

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
theorem seen4 : Colours 7 book7 palette4 0 book7.size :=
  (Colours.join see4_000 see4_075)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.seen4
