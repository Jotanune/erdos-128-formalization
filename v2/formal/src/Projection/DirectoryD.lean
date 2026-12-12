import Projection.Tariffs
import Projection.PartyD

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
def tagD : ℕ → ℕ := id
def bookD : Directory := ⟨tagD,128,
   bundleData% "data/projection/dirDIndex.bin" 2 13696,
   (bundleData% "data/projection/dirDKeys.bin" 4 4098).map Directory.keyOf,
   bundleData% "data/projection/dirDStart.bin" 4 4099,
   bundleData% "data/projection/dirDRows.bin" 1 434543⟩
theorem bookD_size : bookD.keys.size=4098 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.bookD_size
