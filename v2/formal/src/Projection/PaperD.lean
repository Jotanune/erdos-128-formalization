import Projection.Exposure
import Projection.GroupD
import Projection.Frame711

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
def atlasD : Array Packet := (bundleData% "data/projection/atomDbase.bin" 5 78146).map packetOf
def seatsD : Atlas := ⟨atlasD,5,bundleData% "data/projection/atomDcells.bin" 40 9485⟩
def shapesD : Array Rotation := (bundleData% "data/projection/atomDtag.bin" 24 5040).map rotationOf
theorem rotatedD : rotations 7 1 shapesD=true := by native_decide
def placedD := Confirmed partyD h9 frame711 seatsD shapesD
def checkSeatsD := survey partyD h9 frame711 seatsD shapesD
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rotatedD
