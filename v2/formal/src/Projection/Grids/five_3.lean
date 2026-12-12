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
def five_3 : Blocks := bindGrids 512 [(46, 3), (54, 13), (20, 2), (51, 9), (40, 6), (81, 16), (111, 32), (133, 28), (76, 21), (86, 26), (91, 24), (93, 20), (109, 30), (42, 6)]
  (signed 549755813888 (bundleData% "data/projection/five_3/cols.bin" 5 21549))
  (signed 2361183241434822606848 (bundleData% "data/projection/five_3/matrix.bin" 9 45492))
end
end L128.Bound23.Price.Projection

