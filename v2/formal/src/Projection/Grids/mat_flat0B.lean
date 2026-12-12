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
def mat_flat0B : Blocks := bindGrids 2048 [(308, 66), (175, 50), (120, 30)]
  (signed 549755813888 (bundleData% "data/projection/mat_flat0B/cols.bin" 5 32678))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_flat0B/matrix.bin" 8 70246))
end
end L128.Bound23.Price.Projection

