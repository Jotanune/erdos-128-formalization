import Projection.Mixtures.mix5c
import Projection.Mixtures.mix7c
import Projection.Purchases.purchase7c
import Projection.Checks.c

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
theorem income_c : Nine.Certified.{u} letter_c := by
  intro V _ G w bcl tf hw ce hr
  obtain ⟨hs,ht⟩:=Sale.time_ok hr
  exact Nine.sound hw hr priced_c
    (Nine.addition (paid_mix5c tf hw hs ht) (paid_mix7c tf hw hs ht))
    (paid_purchase7c bcl tf hw ce hr)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.income_c
