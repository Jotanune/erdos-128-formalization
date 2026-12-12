import Projection.Label.classD000
import Projection.Label.classD050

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
theorem exactD : actsD.Verified 7 book7 0 book7.size :=
  (Stabilizers.Verified.append classD000 classD050)
theorem lawfulD : Context.Valid partyD :=
  ⟨rootPerm7_ok, rootPerm1_ok, exactD,
   fun i hi=>beq_iff_eq.mp (each_iff.mp hash7 i hi)⟩
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.exactD
#print axioms L128.Bound23.Price.Projection.lawfulD
