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
def mat_flat0D : Blocks := bindGrids 2048 [(0, 0), (0, 0), (29, 5), (36, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (33, 7), (0, 0), (0, 0), (0, 0), (0, 0), (34, 7), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (42, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40, 3), (37, 2), (0, 0), (27, 2), (34, 2), (0, 0), (48, 3), (42, 4), (0, 0), (0, 0), (46, 1), (0, 0), (40, 2), (32, 2), (0, 0), (0, 0), (45, 1), (0, 0), (31, 1), (0, 0), (39, 7), (0, 0), (30, 1), (0, 0), (0, 0), (36, 2), (34, 1), (29, 2), (0, 0), (0, 0), (0, 0), (0, 0), (36, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (54, 2), (0, 0), (0, 0), (31, 1), (0, 0), (0, 0), (0, 0), (0, 0), (30, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  (signed 2147483648 (bundleData% "data/projection/mat_flat0D/cols.bin" 4 2405))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_flat0D/matrix.bin" 8 18309))
end
end L128.Bound23.Price.Projection

