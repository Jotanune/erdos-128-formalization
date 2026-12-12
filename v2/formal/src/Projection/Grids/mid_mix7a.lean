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
def mid_mix7a : Blocks := bindGrids 2048 [(0, 0), (54, 5), (29, 9), (36, 5), (30, 1), (23, 1), (50, 6), (72, 2), (27, 3), (44, 4), (33, 6), (29, 4), (45, 5), (41, 4), (27, 5), (34, 13), (33, 5), (56, 1), (42, 5), (35, 5), (25, 4), (32, 3), (23, 2), (42, 5), (28, 6), (34, 5), (28, 5), (33, 8), (31, 3), (39, 5), (44, 1), (33, 4), (30, 4), (36, 2), (27, 3), (24, 2), (37, 5), (29, 2), (40, 3), (31, 3), (32, 4), (38, 1), (38, 1), (30, 3), (26, 2), (36, 2), (0, 0), (96, 1), (40, 11), (37, 9), (48, 2), (27, 7), (34, 7), (64, 3), (48, 12), (42, 15), (32, 5), (25, 3), (46, 7), (43, 5), (40, 10), (32, 8), (27, 4), (80, 1), (45, 10), (60, 6), (31, 10), (52, 6), (39, 15), (38, 6), (30, 9), (35, 4), (38, 5), (36, 11), (34, 5), (29, 8), (29, 2), (32, 2), (25, 6), (48, 5), (36, 11), (38, 6), (44, 2), (34, 5), (36, 4), (42, 2), (28, 3), (72, 1), (54, 4), (35, 4), (44, 8), (31, 9), (33, 3), (26, 3), (56, 3), (42, 10), (30, 4), (26, 3), (68, 1), (51, 4), (29, 4), (40, 5), (52, 2), (44, 3), (0, 0), (50, 2), (65, 1)]
  (signed 140737488355328 (bundleData% "data/projection/mid_mix7a/cols.bin" 6 18970))
  (signed 154742504910672534362390528 (bundleData% "data/projection/mid_mix7a/matrix.bin" 11 89462))
end
end L128.Bound23.Price.Projection

