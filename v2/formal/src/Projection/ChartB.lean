import Projection.Schedule
import Projection.PaperB
import Projection.DirectoryB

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
def chartB : Schedule 3 3 := ⟨partyB,bookB,h9,frame333,seatsB,shapesB⟩
theorem slotsB : chartB.layout.symbols.size=42083 := by native_decide
theorem hostsB : chartB.graphList.size=1897 := size9
theorem facesB : ∀ k<seatsB.symbols.size,bookB.covers (seatsB.atom k)=true :=
  each_iff.mp (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.slotsB
#print axioms L128.Bound23.Price.Projection.hostsB
#print axioms L128.Bound23.Price.Projection.facesB
