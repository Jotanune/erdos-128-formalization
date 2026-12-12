import Projection.Proofs.gap_pin0
import Projection.Benefits.pin0A
import Projection.Benefits.pin0B
import Projection.Benefits.pin0C
import Projection.Benefits.pin0D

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
theorem good_pin0 [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    Affine.Good tf w raw_pin0.lower :=
  Unlinked.sound tf hw gap_pin0 (sum_unlinked tf (sum_unlinked tf (sum_unlinked tf (paid_pin0A tf hw) (paid_pin0B tf hw)) (paid_pin0C tf hw)) (paid_pin0D tf hw))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.good_pin0
