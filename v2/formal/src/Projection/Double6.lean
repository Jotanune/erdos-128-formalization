import Projection.Double.double6_00000
import Projection.Double.double6_00064
import Projection.Double.double6_00944
import Projection.Double.double6_01824
import Projection.Double.double6_02704
import Projection.Double.double6_03584
import Projection.Double.double6_04464
import Projection.Double.double6_05344
import Projection.Double.double6_06224
import Projection.Double.double6_07104
import Projection.Double.double6_07984
import Projection.Double.double6_08864
import Projection.Double.double6_09744
import Projection.Double.double6_10624
import Projection.Double.double6_11504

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
theorem verified6 : trace6 0 12172 :=
  (Compiled.join (Compiled.join (Compiled.join double6_00000 (Compiled.join double6_00064 double6_00944)) (Compiled.join (Compiled.join double6_01824 double6_02704) (Compiled.join double6_03584 double6_04464))) (Compiled.join (Compiled.join (Compiled.join double6_05344 double6_06224) (Compiled.join double6_07104 double6_07984)) (Compiled.join (Compiled.join double6_08864 double6_09744) (Compiled.join double6_10624 double6_11504))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.verified6
