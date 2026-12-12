import Projection.Tariffs
import Projection.PartyC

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
def tagC : ℕ → ℕ := (fun z=>(bundleData% "data/projection/dirCTag.bin" 2 2048)[z]?.getD 0)
def bookC : Directory := ⟨tagC,2048,
   bundleData% "data/projection/dirCIndex.bin" 2 28672,
   (bundleData% "data/projection/dirCKeys.bin" 4 3175).map Directory.keyOf,
   bundleData% "data/projection/dirCStart.bin" 4 3176,
   bundleData% "data/projection/dirCRows.bin" 2 95934⟩
theorem bookC_size : bookC.keys.size=3175 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.bookC_size
