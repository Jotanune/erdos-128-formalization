import Projection.Exposure
import Projection.GroupB
import Projection.Frame333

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
def atlasB : Array Packet := (bundleData% "data/projection/atomBbase.bin" 5 42083).map packetOf
def seatsB : Atlas := ⟨atlasB,105,bundleData% "data/projection/atomBcells.bin" 40 199185⟩
def shapesB : Array Rotation := (bundleData% "data/projection/atomBtag.bin" 24 216).map rotationOf
theorem rotatedB : rotations 3 3 shapesB=true := by native_decide
def placedB := Confirmed partyB h9 frame333 seatsB shapesB
def checkSeatsB := survey partyB h9 frame333 seatsB shapesB
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rotatedB
