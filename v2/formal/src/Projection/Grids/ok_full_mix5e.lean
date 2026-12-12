import Projection.Grids.test_full_mix5e_000
import Projection.Grids.test_full_mix5e_010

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
theorem ok_full_mix5e : full_mix5e.Marked 0 full_mix5e.grids.size :=
  (Blocks.Marked.join test_full_mix5e_000 test_full_mix5e_010)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.ok_full_mix5e
