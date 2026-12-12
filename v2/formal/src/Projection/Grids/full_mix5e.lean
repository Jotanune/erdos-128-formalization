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
def full_mix5e : Blocks := bindGrids 2048 [(92, 13), (108, 36), (40, 10), (102, 26), (80, 18), (162, 37), (222, 70), (266, 64), (152, 46), (172, 58), (182, 51), (186, 46), (218, 61), (84, 14)]
  (signed 140737488355328 (bundleData% "data/projection/full_mix5e/cols.bin" 6 97414))
  (signed 154742504910672534362390528 (bundleData% "data/projection/full_mix5e/matrix.bin" 11 180935))
end
end L128.Bound23.Price.Projection

