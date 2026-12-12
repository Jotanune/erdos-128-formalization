import Projection.Probes.atC00000
import Projection.Probes.atC00040
import Projection.Probes.atC00140
import Projection.Probes.atC00240
import Projection.Probes.atC00340
import Projection.Probes.atC00440
import Projection.Probes.atC00540
import Projection.Probes.atC00640
import Projection.Probes.atC00740
import Projection.Probes.atC00840
import Projection.Probes.atC00940
import Projection.Probes.atC01040
import Projection.Probes.atC01140
import Projection.Probes.atC01240
import Projection.Probes.atC01340
import Projection.Probes.atC01440
import Projection.Probes.atC01540
import Projection.Probes.atC01640
import Projection.Probes.atC01740
import Projection.Probes.atC01840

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
theorem screenedC : placedC 0 h9.size := by
  rw [size9]
  exact (Confirmed.append (Confirmed.append (Confirmed.append (Confirmed.append atC00000 atC00040) (Confirmed.append atC00140 (Confirmed.append atC00240 atC00340))) (Confirmed.append (Confirmed.append atC00440 atC00540) (Confirmed.append atC00640 (Confirmed.append atC00740 atC00840)))) (Confirmed.append (Confirmed.append (Confirmed.append atC00940 atC01040) (Confirmed.append atC01140 (Confirmed.append atC01240 atC01340))) (Confirmed.append (Confirmed.append atC01440 atC01540) (Confirmed.append atC01640 (Confirmed.append atC01740 atC01840)))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.screenedC
