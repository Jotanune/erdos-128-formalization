import Projection.Schedule
import Projection.PaperD
import Projection.DirectoryD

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
def chartD : Schedule 7 1 := ⟨partyD,bookD,h9,frame711,seatsD,shapesD⟩
theorem slotsD : chartD.layout.symbols.size=78146 := by native_decide
theorem hostsD : chartD.graphList.size=1897 := size9
theorem facesD : ∀ k<seatsD.symbols.size,bookD.covers (seatsD.atom k)=true :=
  each_iff.mp (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.slotsD
#print axioms L128.Bound23.Price.Projection.hostsD
#print axioms L128.Bound23.Price.Projection.facesD
