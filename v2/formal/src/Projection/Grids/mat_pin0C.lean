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
def mat_pin0C : Blocks := bindGrids 2048 [(650, 17), (245, 64), (107, 23), (158, 31), (105, 22), (395, 67), (198, 55), (287, 54), (180, 47), (141, 41), (122, 33), (236, 43), (157, 37), (210, 23)]
  (signed 2147483648 (bundleData% "data/projection/mat_pin0C/cols.bin" 4 128306))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_pin0C/matrix.bin" 8 501181))
end
end L128.Bound23.Price.Projection

