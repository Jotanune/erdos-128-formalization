import Bound23.Ownership
namespace L128.Bound23.Price
open Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem ownsD : classified ⟨UpperA.slab,LedgerD.entries⟩ = true := by decide +kernel
theorem ownsE : classified ⟨UpperB.slab,LedgerE.entries⟩ = true := by decide +kernel
theorem ownsF : classified ⟨Tail.slab,LedgerF.entries⟩ = true := by decide +kernel
end L128.Bound23.Price
#print axioms L128.Bound23.Price.ownsD
#print axioms L128.Bound23.Price.ownsE
#print axioms L128.Bound23.Price.ownsF
