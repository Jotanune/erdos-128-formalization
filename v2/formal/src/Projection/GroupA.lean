import Projection.Label.classA000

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
theorem exactA : actsA.Verified 1 book1 0 book1.size :=
  classA000
theorem lawfulA : Context.Valid partyA :=
  ⟨rootPerm1_ok, rootPerm4_ok, exactA,
   fun i hi=>beq_iff_eq.mp (each_iff.mp hash1 i hi)⟩
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.exactA
#print axioms L128.Bound23.Price.Projection.lawfulA
