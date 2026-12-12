import Projection.Grids.test_five_2_000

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
theorem ok_five_2 : five_2.Marked 0 five_2.grids.size :=
  test_five_2_000
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.ok_five_2
