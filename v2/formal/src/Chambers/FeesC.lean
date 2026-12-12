import Chambers.Portfolio
import Chambers.InputsC
import Price.Plates
import Bound23.LedgerC
namespace L128.Bound23.Price.Chambers
open Lanes
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 262144
def scaleC : Array ℕ := #[6576128000000000000000000000000000000000000, 13152256000000000000000000000000000000000000, 6576128000000000000000000000000000000000000, 6576128, 13152256000000000000000000000000000000000000, 3366977536000]
def entriesC := LedgerC.entries.filter (belongs Central.slab)
theorem sizeC : entriesC.length = 6 := by decide +kernel
end L128.Bound23.Price.Chambers
