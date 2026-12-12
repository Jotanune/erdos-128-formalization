import Projection.Exposure
import Projection.GroupE
import Projection.Frame811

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
def atlasE : Array Packet := (bundleData% "data/projection/atomEbase.bin" 5 724790).map packetOf
def seatsE : Atlas := ⟨atlasE,6,bundleData% "data/projection/atomEcells.bin" 40 73032⟩
def shapesE : Array Rotation := (bundleData% "data/projection/atomEtag.bin" 24 40320).map rotationOf
theorem rotatedE : rotations 8 1 shapesE=true := by native_decide
def placedE := Confirmed partyE h10 frame811 seatsE shapesE
def checkSeatsE := survey partyE h10 frame811 seatsE shapesE
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rotatedE
