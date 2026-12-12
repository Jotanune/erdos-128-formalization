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
def mat_lab0C : Blocks := bindGrids 2048 [(650, 30), (245, 72), (107, 22), (158, 35), (105, 19), (395, 69), (198, 55), (287, 60), (180, 58), (141, 44), (122, 30), (236, 42), (157, 37), (210, 30)]
  (signed 2147483648 (bundleData% "data/projection/mat_lab0C/cols.bin" 4 144709))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_lab0C/matrix.bin" 8 501181))
end
end L128.Bound23.Price.Projection

