import Projection.Probes.atA00000
import Projection.Probes.atA00048
import Projection.Probes.atA00172
import Projection.Probes.atA00296
import Projection.Probes.atA00420
import Projection.Probes.atA00544
import Projection.Probes.atA00668
import Projection.Probes.atA00792
import Projection.Probes.atA00916
import Projection.Probes.atA01040
import Projection.Probes.atA01164
import Projection.Probes.atA01288
import Projection.Probes.atA01412
import Projection.Probes.atA01536
import Projection.Probes.atA01660
import Projection.Probes.atA01784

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
theorem screenedA : placedA 0 h9.size := by
  rw [size9]
  exact (Confirmed.append (Confirmed.append (Confirmed.append (Confirmed.append atA00000 atA00048) (Confirmed.append atA00172 atA00296)) (Confirmed.append (Confirmed.append atA00420 atA00544) (Confirmed.append atA00668 atA00792))) (Confirmed.append (Confirmed.append (Confirmed.append atA00916 atA01040) (Confirmed.append atA01164 atA01288)) (Confirmed.append (Confirmed.append atA01412 atA01536) (Confirmed.append atA01660 atA01784))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.screenedA
