import Projection.Deletion.seenF00000
import Projection.Deletion.seenF00780
import Projection.Deletion.seenF01500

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
theorem provedF : traceF 0 1897 :=
  (Witnessed.append seenF00000 (Witnessed.append seenF00780 seenF01500))
theorem memoF : CoveredDeck readF F 0 1897 :=
  Witnessed.valid (φ:=decode7) provedF (fun i hi=>beq_iff_eq.mp (each_iff.mp hash7 i hi))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.provedF
#print axioms L128.Bound23.Price.Projection.memoF
