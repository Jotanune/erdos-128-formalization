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
def mat_lab1C : Blocks := bindGrids 2048 [(650, 21), (245, 70), (107, 24), (158, 31), (105, 18), (395, 75), (198, 57), (287, 60), (180, 55), (141, 45), (122, 31), (236, 40), (157, 41), (210, 26)]
  (signed 2147483648 (bundleData% "data/projection/mat_lab1C/cols.bin" 4 139651))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_lab1C/matrix.bin" 8 501181))
end
end L128.Bound23.Price.Projection

