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
def mid_mix5a : Blocks := bindGrids 2048 [(46, 9), (54, 20), (20, 7), (51, 17), (40, 13), (81, 27), (111, 43), (133, 45), (76, 30), (86, 34), (91, 35), (93, 31), (109, 41), (42, 11)]
  (signed 140737488355328 (bundleData% "data/projection/mid_mix5a/cols.bin" 6 32169))
  (signed 154742504910672534362390528 (bundleData% "data/projection/mid_mix5a/matrix.bin" 11 45492))
end
end L128.Bound23.Price.Projection

