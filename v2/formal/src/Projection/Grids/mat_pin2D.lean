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
def mat_pin2D : Blocks := bindGrids 2048 [(0, 0), (0, 0), (29, 7), (36, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34, 5), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (42, 1), (0, 0), (0, 0), (0, 0), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40, 2), (37, 1), (0, 0), (27, 2), (34, 1), (0, 0), (48, 1), (42, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (32, 1), (0, 0), (0, 0), (45, 2), (0, 0), (31, 2), (0, 0), (39, 4), (0, 0), (30, 1), (0, 0), (0, 0), (36, 3), (0, 0), (29, 2), (0, 0), (0, 0), (0, 0), (0, 0), (36, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 1), (0, 0), (31, 2), (0, 0), (26, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  (signed 2147483648 (bundleData% "data/projection/mat_pin2D/cols.bin" 4 1549))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_pin2D/matrix.bin" 8 14844))
end
end L128.Bound23.Price.Projection

