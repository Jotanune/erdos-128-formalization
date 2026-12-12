import Bound23.Ownership
namespace L128.Bound23.Price
open Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem ownsA : classified ⟨Lower.slab,LedgerA.entries⟩ = true := by decide +kernel
end L128.Bound23.Price
#print axioms L128.Bound23.Price.ownsA
