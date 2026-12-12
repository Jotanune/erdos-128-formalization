import Projection.Grids.test_full_mix7b_000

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
theorem ok_full_mix7b : full_mix7b.Marked 0 full_mix7b.grids.size :=
  test_full_mix7b_000
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.ok_full_mix7b
