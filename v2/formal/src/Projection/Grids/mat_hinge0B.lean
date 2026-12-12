import Projection.Ink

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
def mat_hinge0B : Blocks := bindGrids 2048 [(308, 81), (175, 57), (120, 36)]
  (signed 2147483648 (bundleData% "data/projection/mat_hinge0B/cols.bin" 4 39243))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_hinge0B/matrix.bin" 8 70246))
end
end L128.Bound23.Price.Projection

