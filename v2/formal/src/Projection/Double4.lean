import Projection.Double.double4_00000
import Projection.Double.double4_00064
import Projection.Double.double4_00384
import Projection.Double.double4_00704
import Projection.Double.double4_01024
import Projection.Double.double4_01344
import Projection.Double.double4_01664
import Projection.Double.double4_01984
import Projection.Double.double4_02304
import Projection.Double.double4_02624
import Projection.Double.double4_02944
import Projection.Double.double4_03264
import Projection.Double.double4_03584
import Projection.Double.double4_03904
import Projection.Double.double4_04224
import Projection.Double.double4_04544
import Projection.Double.double4_04864
import Projection.Double.double4_05184
import Projection.Double.double4_05504
import Projection.Double.double4_05824
import Projection.Double.double4_06144
import Projection.Double.double4_06464
import Projection.Double.double4_06784
import Projection.Double.double4_07104
import Projection.Double.double4_07424
import Projection.Double.double4_07744
import Projection.Double.double4_08064
import Projection.Double.double4_08384
import Projection.Double.double4_08704
import Projection.Double.double4_09024
import Projection.Double.double4_09344
import Projection.Double.double4_09664
import Projection.Double.double4_09984
import Projection.Double.double4_10304
import Projection.Double.double4_10624
import Projection.Double.double4_10944
import Projection.Double.double4_11264
import Projection.Double.double4_11584
import Projection.Double.double4_11904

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
theorem verified4 : trace4 0 12172 :=
  (Compiled.join (Compiled.join (Compiled.join (Compiled.join (Compiled.join double4_00000 double4_00064) (Compiled.join double4_00384 double4_00704)) (Compiled.join (Compiled.join double4_01024 double4_01344) (Compiled.join double4_01664 (Compiled.join double4_01984 double4_02304)))) (Compiled.join (Compiled.join (Compiled.join double4_02624 double4_02944) (Compiled.join double4_03264 (Compiled.join double4_03584 double4_03904))) (Compiled.join (Compiled.join double4_04224 double4_04544) (Compiled.join double4_04864 (Compiled.join double4_05184 double4_05504))))) (Compiled.join (Compiled.join (Compiled.join (Compiled.join double4_05824 double4_06144) (Compiled.join double4_06464 (Compiled.join double4_06784 double4_07104))) (Compiled.join (Compiled.join double4_07424 double4_07744) (Compiled.join double4_08064 (Compiled.join double4_08384 double4_08704)))) (Compiled.join (Compiled.join (Compiled.join double4_09024 double4_09344) (Compiled.join double4_09664 (Compiled.join double4_09984 double4_10304))) (Compiled.join (Compiled.join double4_10624 double4_10944) (Compiled.join double4_11264 (Compiled.join double4_11584 double4_11904))))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.verified4
