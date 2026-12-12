import Projection.Coverage.Cell10_0000
import Projection.Coverage.Cell10_0064
import Projection.Coverage.Cell10_0128
import Projection.Coverage.Cell10_0192
import Projection.Coverage.Cell10_0256
import Projection.Coverage.Cell10_0320
import Projection.Coverage.Cell10_0384
import Projection.Coverage.Cell10_0448
import Projection.Coverage.Cell10_0512
import Projection.Coverage.Cell10_0576
import Projection.Coverage.Cell10_0640
import Projection.Coverage.Cell10_0704
import Projection.Coverage.Cell10_0768
import Projection.Coverage.Cell10_0832
import Projection.Coverage.Cell10_0896
import Projection.Coverage.Cell10_0960
import Projection.Coverage.Cell10_1024
import Projection.Coverage.Cell10_1088
import Projection.Coverage.Cell10_1152
import Projection.Coverage.Cell10_1216
import Projection.Coverage.Cell10_1280
import Projection.Coverage.Cell10_1344
import Projection.Coverage.Cell10_1408
import Projection.Coverage.Cell10_1472
import Projection.Coverage.Cell10_1536
import Projection.Coverage.Cell10_1600
import Projection.Coverage.Cell10_1664
import Projection.Coverage.Cell10_1728
import Projection.Coverage.Cell10_1792
import Projection.Coverage.Cell10_1856
import Projection.Level9

namespace L128.Bound23.Price.Projection
open Host
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

theorem level10 : Complete.{u} 10 h10 := by
  apply advance level9
  rw [size9]
  exact (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append cell10_0000 cell10_0064) cell10_0128) cell10_0192) cell10_0256) cell10_0320) cell10_0384) cell10_0448) cell10_0512) cell10_0576) cell10_0640) cell10_0704) cell10_0768) cell10_0832) cell10_0896) cell10_0960) cell10_1024) cell10_1088) cell10_1152) cell10_1216) cell10_1280) cell10_1344) cell10_1408) cell10_1472) cell10_1536) cell10_1600) cell10_1664) cell10_1728) cell10_1792) cell10_1856)

#print axioms level10
end L128.Bound23.Price.Projection
