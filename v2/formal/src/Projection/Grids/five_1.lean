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
def five_1 : Blocks := bindGrids 512 [(46, 1), (54, 7), (20, 1), (51, 3), (40, 1), (81, 5), (111, 17), (133, 11), (76, 13), (86, 15), (91, 10), (93, 7), (109, 13), (42, 2)]
  (signed 549755813888 (bundleData% "data/projection/five_1/cols.bin" 5 9732))
  (signed 9223372036854775808 (bundleData% "data/projection/five_1/matrix.bin" 8 45492))
end
end L128.Bound23.Price.Projection

