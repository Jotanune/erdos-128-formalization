import Projection.Proofs.gap_hinge0
import Projection.Benefits.hinge0A
import Projection.Benefits.hinge0B
import Projection.Benefits.hinge0C
import Projection.Benefits.hinge0D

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
theorem good_hinge0 [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    Affine.Good tf w raw_hinge0.lower :=
  Unlinked.sound tf hw gap_hinge0 (sum_unlinked tf (sum_unlinked tf (sum_unlinked tf (paid_hinge0A tf hw) (paid_hinge0B tf hw)) (paid_hinge0C tf hw)) (paid_hinge0D tf hw))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.good_hinge0
