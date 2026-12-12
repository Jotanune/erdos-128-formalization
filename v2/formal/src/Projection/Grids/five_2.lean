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
def five_2 : Blocks := bindGrids 512 [(46, 3), (54, 12), (20, 2), (51, 10), (40, 7), (81, 14), (111, 31), (133, 26), (76, 21), (86, 26), (91, 22), (93, 19), (109, 28), (42, 5)]
  (signed 2147483648 (bundleData% "data/projection/five_2/cols.bin" 4 20512))
  (signed 9223372036854775808 (bundleData% "data/projection/five_2/matrix.bin" 8 45492))
end
end L128.Bound23.Price.Projection

