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
def full_mix5c : Blocks := bindGrids 2048 [(92, 14), (108, 34), (40, 10), (102, 29), (80, 19), (162, 41), (222, 74), (266, 71), (152, 50), (172, 59), (182, 55), (186, 49), (218, 65), (84, 15)]
  (signed 140737488355328 (bundleData% "data/projection/full_mix5c/cols.bin" 6 104096))
  (signed 154742504910672534362390528 (bundleData% "data/projection/full_mix5c/matrix.bin" 11 180935))
end
end L128.Bound23.Price.Projection

