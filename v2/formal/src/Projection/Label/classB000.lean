import Projection.PartyB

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
theorem classB000 : actsB.Verified 3 book3 0 3 :=
  Stabilizers.tested (by decide +kernel)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.classB000
