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
def full_mix5d : Blocks := bindGrids 2048 [(92, 17), (108, 35), (40, 11), (102, 30), (80, 23), (162, 43), (222, 77), (266, 76), (152, 52), (172, 60), (182, 55), (186, 51), (218, 69), (84, 18)]
  (signed 140737488355328 (bundleData% "data/projection/full_mix5d/cols.bin" 6 109234))
  (signed 154742504910672534362390528 (bundleData% "data/projection/full_mix5d/matrix.bin" 11 180935))
end
end L128.Bound23.Price.Projection

