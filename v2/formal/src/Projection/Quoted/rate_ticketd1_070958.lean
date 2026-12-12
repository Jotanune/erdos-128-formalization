import Projection.Quoted.ticketd1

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
theorem rate_ticketd1_070958 : chartC.Rates (Hinge.collect ticketd 1) cells_ticketd1 70958 109097 :=
  Schedule.sparsed (Sale.quiet ledger_ticketd 1) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_ticketd1_070958
