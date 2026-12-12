import Bound23.Programs
import Bound23.Census
import Balance.Selection

/- The two outer intervals have a smaller, separately replayable proof. -/
namespace L128.Bound23
open Erdos128 Lanes Universal Cover Price
universe u
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem outside (tf : TriangleFree G) (hw : Normalized w)
    (hr : 2*energy G w ≤ 2617/10000 ∨ 3197/10000 ≤ 2*energy G w) :
    beta G w < 23/1000 :=
  hr.elim (low_program Balance.partitions tf hw) (high_program Balance.partitions tf hw)
end L128.Bound23
#check L128.Bound23.outside
#print axioms L128.Bound23.outside
