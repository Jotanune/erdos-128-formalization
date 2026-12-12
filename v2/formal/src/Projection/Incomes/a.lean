import Projection.Mixtures.mix5a
import Projection.Mixtures.mix7a
import Projection.Purchases.purchase7a
import Projection.Checks.a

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
theorem income_a : Nine.Certified.{u} letter_a := by
  intro V _ G w bcl tf hw ce hr
  obtain ⟨hs,ht⟩:=Sale.time_ok hr
  exact Nine.sound hw hr priced_a
    (Nine.addition (paid_mix5a tf hw hs ht) (paid_mix7a tf hw hs ht))
    (paid_purchase7a bcl tf hw ce hr)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.income_a
