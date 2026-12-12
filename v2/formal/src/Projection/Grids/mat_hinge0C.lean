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
def mat_hinge0C : Blocks := bindGrids 2048 [(650, 1), (245, 50), (107, 12), (158, 12), (105, 6), (395, 26), (198, 34), (287, 27), (180, 37), (141, 29), (122, 16), (236, 21), (157, 18), (210, 6)]
  (signed 2147483648 (bundleData% "data/projection/mat_hinge0C/cols.bin" 4 63204))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_hinge0C/matrix.bin" 8 501181))
end
end L128.Bound23.Price.Projection

