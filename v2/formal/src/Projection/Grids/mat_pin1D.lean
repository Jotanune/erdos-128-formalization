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
def mat_pin1D : Blocks := bindGrids 2048 [(0, 0), (0, 0), (29, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34, 2), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (42, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40, 1), (0, 0), (0, 0), (27, 1), (34, 1), (0, 0), (48, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (32, 2), (0, 0), (0, 0), (45, 1), (0, 0), (31, 1), (0, 0), (39, 1), (0, 0), (0, 0), (0, 0), (0, 0), (36, 2), (0, 0), (29, 2), (0, 0), (0, 0), (25, 1), (0, 0), (36, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 1), (0, 0), (31, 1), (0, 0), (26, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  (signed 2147483648 (bundleData% "data/projection/mat_pin1D/cols.bin" 4 841))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_pin1D/matrix.bin" 8 11871))
end
end L128.Bound23.Price.Projection

