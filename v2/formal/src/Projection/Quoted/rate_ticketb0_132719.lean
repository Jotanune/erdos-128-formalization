import Projection.Quoted.ticketb0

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
theorem rate_ticketb0_132719 : chartC.Rates (Hinge.collect ticketb 0) cells_ticketb0 132719 148237 :=
  Schedule.sparsed (Sale.quiet ledger_ticketb 0) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_ticketb0_132719
