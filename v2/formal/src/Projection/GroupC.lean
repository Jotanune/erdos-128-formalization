import Projection.Label.classC000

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
theorem exactC : actsC.Verified 5 book5 0 book5.size :=
  classC000
theorem lawfulC : Context.Valid partyC :=
  ⟨rootPerm5_ok, rootPerm2_ok, exactC,
   fun i hi=>beq_iff_eq.mp (each_iff.mp hash5 i hi)⟩
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.exactC
#print axioms L128.Bound23.Price.Projection.lawfulC
