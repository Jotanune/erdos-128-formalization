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
def ten4_0 : Blocks := bindGrids 512 [(203, 35), (100, 21), (84, 12), (330, 93), (225, 68), (431, 142), (167, 45)]
  (signed 140737488355328 (bundleData% "data/projection/ten4_0/cols.bin" 6 124920))
  (signed 154742504910672534362390528 (bundleData% "data/projection/ten4_0/matrix.bin" 11 216490))
end
end L128.Bound23.Price.Projection

