import Projection.Portfolio
import Projection.Quoted.hinge1A
import Projection.Quoted.hinge1B
import Projection.Quoted.hinge1C
import Projection.Quoted.hinge1D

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
theorem gap_hinge1 : raw_hinge1.test (fun i=>host_hinge1A i + host_hinge1B i + host_hinge1C i + host_hinge1D i)=true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.gap_hinge1
