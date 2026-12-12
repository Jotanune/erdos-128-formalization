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
def five_0 : Blocks := bindGrids 512 [(46, 1), (54, 11), (20, 2), (51, 5), (40, 3), (81, 9), (111, 24), (133, 18), (76, 14), (86, 20), (91, 16), (93, 12), (109, 19), (42, 2)]
  (signed 549755813888 (bundleData% "data/projection/five_0/cols.bin" 5 14353))
  (signed 2361183241434822606848 (bundleData% "data/projection/five_0/matrix.bin" 9 45492))
end
end L128.Bound23.Price.Projection

