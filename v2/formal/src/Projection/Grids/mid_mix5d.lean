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
def mid_mix5d : Blocks := bindGrids 2048 [(46, 10), (54, 21), (20, 6), (51, 17), (40, 12), (81, 24), (111, 42), (133, 41), (76, 29), (86, 32), (91, 29), (93, 28), (109, 37), (42, 9)]
  (signed 140737488355328 (bundleData% "data/projection/mid_mix5d/cols.bin" 6 29730))
  (signed 154742504910672534362390528 (bundleData% "data/projection/mid_mix5d/matrix.bin" 11 45492))
end
end L128.Bound23.Price.Projection

