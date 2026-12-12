import Projection.Probes.atE00000
import Projection.Probes.atE00240
import Projection.Probes.atE00740
import Projection.Probes.atE01240
import Projection.Probes.atE01740
import Projection.Probes.atE02240
import Projection.Probes.atE02740
import Projection.Probes.atE03240
import Projection.Probes.atE03740
import Projection.Probes.atE04240
import Projection.Probes.atE04740
import Projection.Probes.atE05240
import Projection.Probes.atE05740
import Projection.Probes.atE06240
import Projection.Probes.atE06740
import Projection.Probes.atE07240
import Projection.Probes.atE07740
import Projection.Probes.atE08240
import Projection.Probes.atE08740
import Projection.Probes.atE09240
import Projection.Probes.atE09740
import Projection.Probes.atE10240
import Projection.Probes.atE10740
import Projection.Probes.atE11240
import Projection.Probes.atE11740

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
theorem screenedE : placedE 0 h10.size := by
  rw [size10]
  exact (Confirmed.append (Confirmed.append (Confirmed.append (Confirmed.append atE00000 (Confirmed.append atE00240 atE00740)) (Confirmed.append atE01240 (Confirmed.append atE01740 atE02240))) (Confirmed.append (Confirmed.append atE02740 (Confirmed.append atE03240 atE03740)) (Confirmed.append atE04240 (Confirmed.append atE04740 atE05240)))) (Confirmed.append (Confirmed.append (Confirmed.append atE05740 (Confirmed.append atE06240 atE06740)) (Confirmed.append atE07240 (Confirmed.append atE07740 atE08240))) (Confirmed.append (Confirmed.append atE08740 (Confirmed.append atE09240 atE09740)) (Confirmed.append (Confirmed.append atE10240 atE10740) (Confirmed.append atE11240 atE11740)))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.screenedE
