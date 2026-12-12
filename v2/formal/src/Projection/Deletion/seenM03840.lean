import Projection.Pivots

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
theorem seenM03840 : traceM 3840 4560 :=
  inspected (show scanM 3840 4560 = true by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.seenM03840
