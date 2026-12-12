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
def full_mix5b : Blocks := bindGrids 2048 [(92, 15), (108, 35), (40, 7), (102, 27), (80, 21), (162, 41), (222, 73), (266, 71), (152, 52), (172, 56), (182, 54), (186, 50), (218, 65), (84, 19)]
  (signed 140737488355328 (bundleData% "data/projection/full_mix5b/cols.bin" 6 104038))
  (signed 154742504910672534362390528 (bundleData% "data/projection/full_mix5b/matrix.bin" 11 180935))
end
end L128.Bound23.Price.Projection

