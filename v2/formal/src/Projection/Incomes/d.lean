import Projection.Mixtures.mix5d
import Projection.Mixtures.mix7d
import Projection.Purchases.purchase7d
import Projection.Checks.d
import Projection.Voucher.ticketd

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
theorem income_d : Nine.Certified.{u} letter_d := by
  intro V _ G w bcl tf hw ce hr
  obtain ⟨hs,ht⟩:=Sale.time_ok hr
  exact Nine.sound hw hr priced_d
    (Nine.addition (paid_mix5d tf hw hs ht) (paid_mix7d tf hw hs ht))
    (Nine.addition (paid_purchase7d bcl tf hw ce hr) (paid_ticketd bcl tf hw ce hr))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.income_d
