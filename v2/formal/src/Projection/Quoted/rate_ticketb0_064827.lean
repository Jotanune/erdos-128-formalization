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
theorem rate_ticketb0_064827 : chartC.Rates (Hinge.collect ticketb 0) cells_ticketb0 64827 132719 :=
  Schedule.sparsed (Sale.quiet ledger_ticketb 0) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_ticketb0_064827
