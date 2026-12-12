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
def mat_flat0C : Blocks := bindGrids 2048 [(650, 1), (245, 51), (107, 8), (158, 12), (105, 2), (395, 35), (198, 36), (287, 30), (180, 34), (141, 31), (122, 16), (236, 21), (157, 19), (210, 7)]
  (signed 2147483648 (bundleData% "data/projection/mat_flat0C/cols.bin" 4 67522))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_flat0C/matrix.bin" 8 501181))
end
end L128.Bound23.Price.Projection

