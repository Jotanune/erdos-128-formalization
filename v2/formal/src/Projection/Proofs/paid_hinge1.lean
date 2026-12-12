import Projection.Proofs.gap_hinge1
import Projection.Benefits.hinge1A
import Projection.Benefits.hinge1B
import Projection.Benefits.hinge1C
import Projection.Benefits.hinge1D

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
theorem good_hinge1 [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    Affine.Good tf w raw_hinge1.lower :=
  Unlinked.sound tf hw gap_hinge1 (sum_unlinked tf (sum_unlinked tf (sum_unlinked tf (paid_hinge1A tf hw) (paid_hinge1B tf hw)) (paid_hinge1C tf hw)) (paid_hinge1D tf hw))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.good_hinge1
