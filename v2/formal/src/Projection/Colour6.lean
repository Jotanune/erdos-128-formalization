import Projection.Swatch.see6_000
import Projection.Swatch.see6_092
import Projection.Swatch.see6_184
import Projection.Swatch.see6_276
import Projection.Swatch.see6_368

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
theorem seen6 : Colours 8 book8 palette6 0 book8.size :=
  (Colours.join (Colours.join see6_000 see6_092) (Colours.join see6_184 (Colours.join see6_276 see6_368)))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.seen6
