import Projection.Deletion.seenD00000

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
theorem provedD : traceD 0 1897 :=
  seenD00000
theorem memoD : CoveredDeck readD D 0 1897 :=
  Witnessed.valid (φ:=decode8) provedD (fun i hi=>beq_iff_eq.mp (each_iff.mp hash8 i hi))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.provedD
#print axioms L128.Bound23.Price.Projection.memoD
