import Projection.Proofs.gap_pin2
import Projection.Benefits.pin2A
import Projection.Benefits.pin2B
import Projection.Benefits.pin2C
import Projection.Benefits.pin2D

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
theorem good_pin2 [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    Affine.Good tf w raw_pin2.lower :=
  Unlinked.sound tf hw gap_pin2 (sum_unlinked tf (sum_unlinked tf (sum_unlinked tf (paid_pin2A tf hw) (paid_pin2B tf hw)) (paid_pin2C tf hw)) (paid_pin2D tf hw))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.good_pin2
