import Projection.Schedule
import Projection.PaperE
import Projection.DirectoryE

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
def chartE : Schedule 8 1 := ⟨partyE,bookE,h10,frame811,seatsE,shapesE⟩
theorem slotsE : chartE.layout.symbols.size=724790 := by native_decide
theorem hostsE : chartE.graphList.size=12172 := size10
theorem facesE : ∀ k<seatsE.symbols.size,bookE.covers (seatsE.atom k)=true :=
  each_iff.mp (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.slotsE
#print axioms L128.Bound23.Price.Projection.hostsE
#print axioms L128.Bound23.Price.Projection.facesE
