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
def mid_mix5c : Blocks := bindGrids 2048 [(46, 11), (54, 20), (20, 6), (51, 17), (40, 11), (81, 23), (111, 42), (133, 42), (76, 29), (86, 34), (91, 33), (93, 29), (109, 40), (42, 10)]
  (signed 140737488355328 (bundleData% "data/projection/mid_mix5c/cols.bin" 6 30732))
  (signed 154742504910672534362390528 (bundleData% "data/projection/mid_mix5c/matrix.bin" 11 45492))
end
end L128.Bound23.Price.Projection

