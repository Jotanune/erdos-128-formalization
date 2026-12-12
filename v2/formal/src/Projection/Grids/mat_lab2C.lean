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
def mat_lab2C : Blocks := bindGrids 2048 [(650, 21), (245, 71), (107, 25), (158, 30), (105, 15), (395, 67), (198, 57), (287, 61), (180, 59), (141, 44), (122, 30), (236, 43), (157, 39), (210, 26)]
  (signed 2147483648 (bundleData% "data/projection/mat_lab2C/cols.bin" 4 137508))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_lab2C/matrix.bin" 8 501181))
end
end L128.Bound23.Price.Projection

