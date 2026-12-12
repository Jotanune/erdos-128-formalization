import Projection.PartyA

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
theorem classA000 : actsA.Verified 1 book1 0 1 :=
  Stabilizers.tested (by decide +kernel)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.classA000
