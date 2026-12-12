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
def mid_mix7c : Blocks := bindGrids 2048 [(0, 0), (54, 5), (29, 9), (36, 8), (30, 1), (0, 0), (50, 4), (72, 3), (27, 3), (44, 2), (33, 7), (29, 5), (45, 4), (41, 3), (27, 6), (34, 14), (33, 6), (56, 1), (42, 4), (35, 2), (25, 4), (32, 3), (23, 2), (42, 8), (28, 5), (34, 3), (28, 4), (33, 8), (31, 3), (39, 4), (44, 2), (33, 3), (30, 5), (36, 3), (27, 3), (24, 2), (37, 4), (29, 1), (40, 3), (31, 2), (32, 4), (38, 2), (38, 1), (30, 3), (26, 1), (36, 2), (0, 0), (0, 0), (40, 11), (37, 11), (48, 2), (27, 7), (34, 7), (64, 3), (48, 11), (42, 15), (32, 4), (25, 3), (46, 7), (43, 4), (40, 8), (32, 8), (27, 4), (80, 1), (45, 9), (60, 6), (31, 9), (52, 7), (39, 15), (38, 7), (30, 10), (35, 6), (38, 5), (36, 11), (34, 5), (29, 9), (29, 4), (32, 1), (25, 6), (48, 3), (36, 9), (38, 6), (44, 4), (34, 6), (36, 4), (42, 1), (28, 4), (72, 1), (54, 5), (35, 7), (44, 7), (31, 8), (33, 3), (26, 4), (56, 2), (42, 11), (30, 7), (26, 3), (68, 1), (51, 3), (29, 2), (40, 5), (52, 3), (44, 2), (0, 0), (50, 2), (65, 1)]
  (signed 140737488355328 (bundleData% "data/projection/mid_mix7c/cols.bin" 6 18786))
  (signed 154742504910672534362390528 (bundleData% "data/projection/mid_mix7c/matrix.bin" 11 84530))
end
end L128.Bound23.Price.Projection

