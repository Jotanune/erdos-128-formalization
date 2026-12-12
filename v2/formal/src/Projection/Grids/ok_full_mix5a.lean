import Projection.Grids.test_full_mix5a_000
import Projection.Grids.test_full_mix5a_010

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
theorem ok_full_mix5a : full_mix5a.Marked 0 full_mix5a.grids.size :=
  (Blocks.Marked.join test_full_mix5a_000 test_full_mix5a_010)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.ok_full_mix5a
