import Projection.Schedule
import Projection.PaperA
import Projection.DirectoryA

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
def chartA : Schedule 1 4 := ⟨partyA,bookA,h9,frame144,seatsA,shapesA⟩
theorem slotsA : chartA.layout.symbols.size=1225 := by native_decide
theorem hostsA : chartA.graphList.size=1897 := size9
theorem facesA : ∀ k<seatsA.symbols.size,bookA.covers (seatsA.atom k)=true :=
  each_iff.mp (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.slotsA
#print axioms L128.Bound23.Price.Projection.hostsA
#print axioms L128.Bound23.Price.Projection.facesA
