import Projection.Portfolio
import Projection.Quoted.pin2A
import Projection.Quoted.pin2B
import Projection.Quoted.pin2C
import Projection.Quoted.pin2D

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
theorem gap_pin2 : raw_pin2.test (fun i=>host_pin2A i + host_pin2B i + host_pin2C i + host_pin2D i)=true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.gap_pin2
