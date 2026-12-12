import Projection.Proofs.gap_pin1
import Projection.Benefits.pin1A
import Projection.Benefits.pin1B
import Projection.Benefits.pin1C
import Projection.Benefits.pin1D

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
theorem good_pin1 [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    Affine.Good tf w raw_pin1.lower :=
  Unlinked.sound tf hw gap_pin1 (sum_unlinked tf (sum_unlinked tf (sum_unlinked tf (paid_pin1A tf hw) (paid_pin1B tf hw)) (paid_pin1C tf hw)) (paid_pin1D tf hw))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.good_pin1
