import Projection.Mixtures.mix5b
import Projection.Mixtures.mix7b
import Projection.Purchases.purchase7b
import Projection.Checks.b
import Projection.Voucher.ticketb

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
theorem income_b : Nine.Certified.{u} letter_b := by
  intro V _ G w bcl tf hw ce hr
  obtain ⟨hs,ht⟩:=Sale.time_ok hr
  exact Nine.sound hw hr priced_b
    (Nine.addition (paid_mix5b tf hw hs ht) (paid_mix7b tf hw hs ht))
    (Nine.addition (paid_purchase7b bcl tf hw ce hr) (paid_ticketb bcl tf hw ce hr))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.income_b
