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
def mid_mix5e : Blocks := bindGrids 2048 [(46, 6), (54, 19), (20, 5), (51, 14), (40, 10), (81, 21), (111, 39), (133, 37), (76, 27), (86, 30), (91, 28), (93, 25), (109, 34), (42, 7)]
  (signed 140737488355328 (bundleData% "data/projection/mid_mix5e/cols.bin" 6 26972))
  (signed 604462909807314587353088 (bundleData% "data/projection/mid_mix5e/matrix.bin" 10 45492))
end
end L128.Bound23.Price.Projection

