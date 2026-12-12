import Projection.Exposure
import Projection.GroupA
import Projection.Frame144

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
def atlasA : Array Packet := (bundleData% "data/projection/atomAbase.bin" 5 1225).map packetOf
def seatsA : Atlas := ⟨atlasA,40,bundleData% "data/projection/atomAcells.bin" 40 75880⟩
def shapesA : Array Rotation := (bundleData% "data/projection/atomAtag.bin" 24 576).map rotationOf
theorem rotatedA : rotations 1 4 shapesA=true := by native_decide
def placedA := Confirmed partyA h9 frame144 seatsA shapesA
def checkSeatsA := survey partyA h9 frame144 seatsA shapesA
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rotatedA
