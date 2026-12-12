import Projection.Schedule
import Projection.PaperC
import Projection.DirectoryC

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
def chartC : Schedule 5 2 := ⟨partyC,bookC,h9,frame522,seatsC,shapesC⟩
theorem slotsC : chartC.layout.symbols.size=148237 := by native_decide
theorem hostsC : chartC.graphList.size=1897 := size9
theorem facesC : ∀ k<seatsC.symbols.size,bookC.covers (seatsC.atom k)=true :=
  each_iff.mp (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.slotsC
#print axioms L128.Bound23.Price.Projection.hostsC
#print axioms L128.Bound23.Price.Projection.facesC
