import Projection.Binder
import Projection.Laws5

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

open Lanes

theorem fixed_receipt : checks .fixed (fixedTest proven5)=true := by native_decide

/-- All placements of the five invariant conditional forms in the four
applicable programs, checked directly on their charged integer ordinates. -/
theorem fixed {p : Program} (hp : p∈programs) :
    Paid.{u} p.slab (p.rows.filter (tagged .fixed p.slab)) :=
  fixed_paid fixed_receipt (fun h _ _ _ _ tf hw=>laws5 h tf hw) hp

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.fixed_receipt
#print axioms L128.Bound23.Price.Projection.fixed
