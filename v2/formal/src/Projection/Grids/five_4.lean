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
def five_4 : Blocks := bindGrids 512 [(46, 3), (54, 13), (20, 3), (51, 9), (40, 7), (81, 16), (111, 33), (133, 28), (76, 21), (86, 25), (91, 25), (93, 20), (109, 29), (42, 5)]
  (signed 549755813888 (bundleData% "data/projection/five_4/cols.bin" 5 21574))
  (signed 2361183241434822606848 (bundleData% "data/projection/five_4/matrix.bin" 9 45492))
end
end L128.Bound23.Price.Projection

