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
def mid_mix5b : Blocks := bindGrids 2048 [(46, 10), (54, 21), (20, 5), (51, 17), (40, 13), (81, 26), (111, 43), (133, 42), (76, 31), (86, 32), (91, 32), (93, 31), (109, 39), (42, 12)]
  (signed 140737488355328 (bundleData% "data/projection/mid_mix5b/cols.bin" 6 31204))
  (signed 154742504910672534362390528 (bundleData% "data/projection/mid_mix5b/matrix.bin" 11 45492))
end
end L128.Bound23.Price.Projection

