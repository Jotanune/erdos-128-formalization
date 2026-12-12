import Projection.Portfolio
import Projection.Quoted.pin1A
import Projection.Quoted.pin1B
import Projection.Quoted.pin1C
import Projection.Quoted.pin1D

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
theorem gap_pin1 : raw_pin1.test (fun i=>host_pin1A i + host_pin1B i + host_pin1C i + host_pin1D i)=true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.gap_pin1
