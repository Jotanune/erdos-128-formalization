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
def mid_mix7e : Blocks := bindGrids 2048 [(0, 0), (54, 5), (29, 7), (36, 7), (0, 0), (0, 0), (50, 2), (0, 0), (0, 0), (44, 1), (33, 6), (29, 3), (45, 3), (41, 2), (27, 4), (34, 17), (33, 6), (0, 0), (42, 2), (35, 3), (25, 1), (32, 1), (23, 2), (42, 8), (28, 3), (34, 2), (28, 4), (33, 9), (31, 1), (39, 3), (0, 0), (33, 4), (30, 4), (36, 1), (27, 1), (24, 2), (37, 3), (29, 1), (40, 4), (31, 1), (32, 3), (38, 1), (0, 0), (0, 0), (0, 0), (36, 2), (0, 0), (0, 0), (40, 13), (37, 12), (48, 1), (27, 8), (34, 8), (0, 0), (48, 13), (42, 13), (32, 4), (25, 2), (46, 7), (43, 3), (40, 9), (32, 9), (27, 4), (0, 0), (45, 12), (60, 3), (31, 10), (52, 7), (39, 17), (38, 6), (30, 10), (35, 3), (38, 3), (36, 12), (34, 7), (29, 9), (29, 1), (32, 1), (25, 4), (48, 4), (36, 12), (38, 6), (44, 3), (34, 3), (36, 3), (42, 1), (28, 4), (0, 0), (54, 3), (35, 7), (44, 8), (31, 10), (33, 1), (26, 4), (56, 1), (42, 13), (30, 7), (0, 0), (0, 0), (51, 4), (0, 0), (40, 2), (52, 1), (0, 0), (0, 0), (50, 1), (0, 0)]
  (signed 140737488355328 (bundleData% "data/projection/mid_mix7e/cols.bin" 6 16195))
  (signed 604462909807314587353088 (bundleData% "data/projection/mid_mix7e/matrix.bin" 10 62701))
end
end L128.Bound23.Price.Projection

