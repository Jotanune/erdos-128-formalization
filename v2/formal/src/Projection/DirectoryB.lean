import Projection.Tariffs
import Projection.PartyB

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
def tagB : ℕ → ℕ := (fun z=>(bundleData% "data/projection/dirBTag.bin" 2 4096)[z]?.getD 0)
def bookB : Directory := ⟨tagB,4096,
   bundleData% "data/projection/dirBIndex.bin" 2 12288,
   (bundleData% "data/projection/dirBKeys.bin" 4 603).map Directory.keyOf,
   bundleData% "data/projection/dirBStart.bin" 4 604,
   bundleData% "data/projection/dirBRows.bin" 2 2438⟩
theorem bookB_size : bookB.keys.size=603 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.bookB_size
