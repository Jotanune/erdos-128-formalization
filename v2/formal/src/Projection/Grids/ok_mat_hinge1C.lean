import Projection.Grids.test_mat_hinge1C_000
import Projection.Grids.test_mat_hinge1C_005
import Projection.Grids.test_mat_hinge1C_007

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
theorem ok_mat_hinge1C : mat_hinge1C.Marked 0 mat_hinge1C.grids.size :=
  (Blocks.Marked.join test_mat_hinge1C_000 (Blocks.Marked.join test_mat_hinge1C_005 test_mat_hinge1C_007))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.ok_mat_hinge1C
