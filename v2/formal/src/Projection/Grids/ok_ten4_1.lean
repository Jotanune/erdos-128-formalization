import Projection.Grids.test_ten4_1_000
import Projection.Grids.test_ten4_1_005
import Projection.Grids.test_ten4_1_006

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
theorem ok_ten4_1 : ten4_1.Marked 0 ten4_1.grids.size :=
  (Blocks.Marked.join test_ten4_1_000 (Blocks.Marked.join test_ten4_1_005 test_ten4_1_006))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.ok_ten4_1
