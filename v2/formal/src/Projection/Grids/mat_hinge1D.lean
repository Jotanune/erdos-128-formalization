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
def mat_hinge1D : Blocks := bindGrids 2048 [(0, 0), (54, 5), (29, 9), (36, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (44, 1), (33, 8), (0, 0), (0, 0), (0, 0), (0, 0), (34, 9), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (42, 2), (28, 2), (0, 0), (0, 0), (33, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40, 5), (37, 4), (0, 0), (27, 2), (34, 2), (0, 0), (48, 6), (42, 8), (0, 0), (0, 0), (46, 1), (0, 0), (40, 2), (32, 4), (0, 0), (0, 0), (45, 7), (0, 0), (31, 3), (52, 1), (39, 11), (38, 1), (30, 4), (0, 0), (38, 1), (36, 4), (34, 1), (29, 3), (0, 0), (0, 0), (0, 0), (0, 0), (36, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 4), (44, 2), (31, 1), (0, 0), (26, 1), (0, 0), (42, 2), (30, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  (signed 2147483648 (bundleData% "data/projection/mat_hinge1D/cols.bin" 4 4661))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_hinge1D/matrix.bin" 8 26000))
end
end L128.Bound23.Price.Projection

