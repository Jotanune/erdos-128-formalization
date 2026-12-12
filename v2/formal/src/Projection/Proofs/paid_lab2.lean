import Projection.Proofs.gap_lab2
import Projection.Benefits.lab2C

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
theorem good_lab2 [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    Affine.Good tf w raw_lab2.lower :=
  Unlinked.sound tf hw gap_lab2 (paid_lab2C tf hw)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.good_lab2
