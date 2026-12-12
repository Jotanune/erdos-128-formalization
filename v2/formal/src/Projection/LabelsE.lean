import Projection.Directory.rowE00000
import Projection.Directory.rowE00003
import Projection.Directory.rowE00010
import Projection.Directory.rowE00017
import Projection.Directory.rowE00024
import Projection.Directory.rowE00031
import Projection.Directory.rowE00038
import Projection.Directory.rowE00045
import Projection.Directory.rowE00052
import Projection.Directory.rowE00059
import Projection.Directory.rowE00066
import Projection.Directory.rowE00073
import Projection.Directory.rowE00080
import Projection.Directory.rowE00087
import Projection.Directory.rowE00299
import Projection.Directory.rowE10654
import Projection.Directory.rowE19791
import Projection.Directory.rowE23266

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
theorem labelsE : bookE.Audited partyE 0 bookE.keys.size := by
  rw [bookE_size]
  exact (Directory.Audited.append (Directory.Audited.append (Directory.Audited.append (Directory.Audited.append rowE00000 rowE00003) (Directory.Audited.append rowE00010 rowE00017)) (Directory.Audited.append (Directory.Audited.append rowE00024 rowE00031) (Directory.Audited.append rowE00038 (Directory.Audited.append rowE00045 rowE00052)))) (Directory.Audited.append (Directory.Audited.append (Directory.Audited.append rowE00059 rowE00066) (Directory.Audited.append rowE00073 rowE00080)) (Directory.Audited.append (Directory.Audited.append rowE00087 rowE00299) (Directory.Audited.append rowE10654 (Directory.Audited.append rowE19791 rowE23266)))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.labelsE
