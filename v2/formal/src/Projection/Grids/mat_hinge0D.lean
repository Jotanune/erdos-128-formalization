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
def mat_hinge0D : Blocks := bindGrids 2048 [(0, 0), (54, 1), (29, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34, 5), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (42, 1), (0, 0), (0, 0), (0, 0), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40, 2), (37, 2), (0, 0), (27, 1), (0, 0), (0, 0), (48, 1), (42, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (45, 2), (0, 0), (31, 1), (0, 0), (39, 6), (0, 0), (0, 0), (0, 0), (0, 0), (36, 1), (0, 0), (29, 1), (0, 0), (0, 0), (25, 1), (0, 0), (36, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  (signed 2147483648 (bundleData% "data/projection/mat_hinge0D/cols.bin" 4 1322))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_hinge0D/matrix.bin" 8 13419))
end
end L128.Bound23.Price.Projection

