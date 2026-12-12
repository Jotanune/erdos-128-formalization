import Projection.Portfolio
import Projection.Quoted.flat0A
import Projection.Quoted.flat0B
import Projection.Quoted.flat0C
import Projection.Quoted.flat0D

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
theorem gap_flat0 : raw_flat0.test (fun i=>host_flat0A i + host_flat0B i + host_flat0C i + host_flat0D i)=true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.gap_flat0
