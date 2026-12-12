import Projection.Coverage.Cell9_0000
import Projection.Coverage.Cell9_0064
import Projection.Coverage.Cell9_0128
import Projection.Coverage.Cell9_0192
import Projection.Coverage.Cell9_0256
import Projection.Coverage.Cell9_0320
import Projection.Coverage.Cell9_0384

namespace L128.Bound23.Price.Projection
open Host
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

theorem level9 : Complete.{u} 9 h9 := by
  apply advance start8
  rw [size8]
  exact (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append (Covered.append cell9_0000 cell9_0064) cell9_0128) cell9_0192) cell9_0256) cell9_0320) cell9_0384)

#print axioms level9
end L128.Bound23.Price.Projection
