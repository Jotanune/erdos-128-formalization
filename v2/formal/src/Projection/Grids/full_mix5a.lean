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
def full_mix5a : Blocks := bindGrids 2048 [(92, 13), (108, 32), (40, 10), (102, 25), (80, 17), (162, 42), (222, 73), (266, 70), (152, 48), (172, 58), (182, 55), (186, 49), (218, 66), (84, 16)]
  (signed 140737488355328 (bundleData% "data/projection/full_mix5a/cols.bin" 6 102720))
  (signed 154742504910672534362390528 (bundleData% "data/projection/full_mix5a/matrix.bin" 11 180935))
end
end L128.Bound23.Price.Projection

