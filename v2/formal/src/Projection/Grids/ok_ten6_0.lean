import Projection.Grids.test_ten6_0_000
import Projection.Grids.test_ten6_0_026
import Projection.Grids.test_ten6_0_033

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
theorem ok_ten6_0 : ten6_0.Marked 0 ten6_0.grids.size :=
  (Blocks.Marked.join test_ten6_0_000 (Blocks.Marked.join test_ten6_0_026 test_ten6_0_033))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.ok_ten6_0
