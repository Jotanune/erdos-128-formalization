import Projection.Mixtures.mix5e
import Projection.Mixtures.mix7e
import Projection.Purchases.purchase7e
import Projection.Checks.e
import Projection.Voucher.tickete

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
theorem income_e : Nine.Certified.{u} letter_e := by
  intro V _ G w bcl tf hw ce hr
  obtain ⟨hs,ht⟩:=Sale.time_ok hr
  exact Nine.sound hw hr priced_e
    (Nine.addition (paid_mix5e tf hw hs ht) (paid_mix7e tf hw hs ht))
    (Nine.addition (paid_purchase7e bcl tf hw ce hr) (paid_tickete bcl tf hw ce hr))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.income_e
