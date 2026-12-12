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
def mat_hinge1C : Blocks := bindGrids 2048 [(650, 20), (245, 68), (107, 20), (158, 23), (105, 8), (395, 58), (198, 48), (287, 47), (180, 46), (141, 38), (122, 21), (236, 34), (157, 27), (210, 12)]
  (signed 2147483648 (bundleData% "data/projection/mat_hinge1C/cols.bin" 4 113160))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_hinge1C/matrix.bin" 8 501181))
end
end L128.Bound23.Price.Projection

