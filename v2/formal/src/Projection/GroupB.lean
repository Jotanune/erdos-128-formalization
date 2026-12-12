import Projection.Label.classB000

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
theorem exactB : actsB.Verified 3 book3 0 book3.size :=
  classB000
theorem lawfulB : Context.Valid partyB :=
  ⟨rootPerm3_ok, rootPerm3_ok, exactB,
   fun i hi=>beq_iff_eq.mp (each_iff.mp hash3 i hi)⟩
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.exactB
#print axioms L128.Bound23.Price.Projection.lawfulB
