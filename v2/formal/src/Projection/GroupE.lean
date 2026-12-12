import Projection.Label.classE000
import Projection.Label.classE005
import Projection.Label.classE025
import Projection.Label.classE045
import Projection.Label.classE065
import Projection.Label.classE085
import Projection.Label.classE105
import Projection.Label.classE125
import Projection.Label.classE145
import Projection.Label.classE165
import Projection.Label.classE185
import Projection.Label.classE205
import Projection.Label.classE225
import Projection.Label.classE245
import Projection.Label.classE265
import Projection.Label.classE285
import Projection.Label.classE305
import Projection.Label.classE325
import Projection.Label.classE345
import Projection.Label.classE365
import Projection.Label.classE385
import Projection.Label.classE405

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
theorem exactE : actsE.Verified 8 book8 0 book8.size :=
  (Stabilizers.Verified.append (Stabilizers.Verified.append (Stabilizers.Verified.append (Stabilizers.Verified.append classE000 classE005) (Stabilizers.Verified.append classE025 (Stabilizers.Verified.append classE045 classE065))) (Stabilizers.Verified.append (Stabilizers.Verified.append classE085 (Stabilizers.Verified.append classE105 classE125)) (Stabilizers.Verified.append classE145 (Stabilizers.Verified.append classE165 classE185)))) (Stabilizers.Verified.append (Stabilizers.Verified.append (Stabilizers.Verified.append classE205 classE225) (Stabilizers.Verified.append classE245 (Stabilizers.Verified.append classE265 classE285))) (Stabilizers.Verified.append (Stabilizers.Verified.append classE305 (Stabilizers.Verified.append classE325 classE345)) (Stabilizers.Verified.append classE365 (Stabilizers.Verified.append classE385 classE405)))))
theorem lawfulE : Context.Valid partyE :=
  ⟨Even.perms_ok, rootPerm1_ok, exactE,
   fun i hi=>beq_iff_eq.mp (each_iff.mp hash8 i hi)⟩
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.exactE
#print axioms L128.Bound23.Price.Projection.lawfulE
