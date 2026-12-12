import Projection.Deletion.seenM00000
import Projection.Deletion.seenM00096
import Projection.Deletion.seenM00960
import Projection.Deletion.seenM01680
import Projection.Deletion.seenM02400
import Projection.Deletion.seenM03120
import Projection.Deletion.seenM03840
import Projection.Deletion.seenM04560
import Projection.Deletion.seenM05280
import Projection.Deletion.seenM06000
import Projection.Deletion.seenM06720
import Projection.Deletion.seenM07440
import Projection.Deletion.seenM08160
import Projection.Deletion.seenM08880
import Projection.Deletion.seenM09600
import Projection.Deletion.seenM10320
import Projection.Deletion.seenM11040
import Projection.Deletion.seenM11760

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
theorem provedM : traceM 0 12172 :=
  (Witnessed.append (Witnessed.append (Witnessed.append (Witnessed.append seenM00000 seenM00096) (Witnessed.append seenM00960 seenM01680)) (Witnessed.append (Witnessed.append seenM02400 seenM03120) (Witnessed.append seenM03840 (Witnessed.append seenM04560 seenM05280)))) (Witnessed.append (Witnessed.append (Witnessed.append seenM06000 seenM06720) (Witnessed.append seenM07440 seenM08160)) (Witnessed.append (Witnessed.append seenM08880 seenM09600) (Witnessed.append seenM10320 (Witnessed.append seenM11040 seenM11760)))))
theorem memoM : CoveredDeck readM M 0 12172 :=
  Witnessed.valid (φ:=decode8) provedM (fun i hi=>beq_iff_eq.mp (each_iff.mp hash8 i hi))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.provedM
#print axioms L128.Bound23.Price.Projection.memoM
