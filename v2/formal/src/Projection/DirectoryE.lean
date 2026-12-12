import Projection.Tariffs
import Projection.PartyE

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
def tagE : ℕ → ℕ := id
def bookE : Directory := ⟨tagE,256,
   bundleData% "data/projection/dirEIndex.bin" 2 104960,
   (bundleData% "data/projection/dirEKeys.bin" 4 23310).map Directory.keyOf,
   bundleData% "data/projection/dirEStart.bin" 4 23311,
   bundleData% "data/projection/dirERows.bin" 1 4892629⟩
theorem bookE_size : bookE.keys.size=23310 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.bookE_size
