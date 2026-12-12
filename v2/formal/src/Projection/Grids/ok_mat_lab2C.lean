import Projection.Grids.test_mat_lab2C_000
import Projection.Grids.test_mat_lab2C_003
import Projection.Grids.test_mat_lab2C_006
import Projection.Grids.test_mat_lab2C_012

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
theorem ok_mat_lab2C : mat_lab2C.Marked 0 mat_lab2C.grids.size :=
  (Blocks.Marked.join (Blocks.Marked.join test_mat_lab2C_000 test_mat_lab2C_003) (Blocks.Marked.join test_mat_lab2C_006 test_mat_lab2C_012))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.ok_mat_lab2C
