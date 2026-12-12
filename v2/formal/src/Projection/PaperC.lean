import Projection.Exposure
import Projection.GroupC
import Projection.Frame522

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
def atlasC : Array Packet := (bundleData% "data/projection/atomCbase.bin" 5 148237).map packetOf
def seatsC : Atlas := ⟨atlasC,48,bundleData% "data/projection/atomCcells.bin" 40 91056⟩
def shapesC : Array Rotation := (bundleData% "data/projection/atomCtag.bin" 24 480).map rotationOf
theorem rotatedC : rotations 5 2 shapesC=true := by native_decide
def placedC := Confirmed partyC h9 frame522 seatsC shapesC
def checkSeatsC := survey partyC h9 frame522 seatsC shapesC
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rotatedC
