import Projection.Grids.test_ten6_1_000
import Projection.Grids.test_ten6_1_025
import Projection.Grids.test_ten6_1_028
import Projection.Grids.test_ten6_1_034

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
theorem ok_ten6_1 : ten6_1.Marked 0 ten6_1.grids.size :=
  (Blocks.Marked.join (Blocks.Marked.join test_ten6_1_000 test_ten6_1_025) (Blocks.Marked.join test_ten6_1_028 test_ten6_1_034))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.ok_ten6_1
