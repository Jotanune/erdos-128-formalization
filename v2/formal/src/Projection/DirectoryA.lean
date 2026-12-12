import Projection.Tariffs
import Projection.PartyA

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
def tagA : ℕ → ℕ := (fun z=>(bundleData% "data/projection/dirATag.bin" 2 1024)[z]?.getD 0)
def bookA : Directory := ⟨tagA,1024,
   bundleData% "data/projection/dirAIndex.bin" 2 1024,
   (bundleData% "data/projection/dirAKeys.bin" 4 35).map Directory.keyOf,
   bundleData% "data/projection/dirAStart.bin" 4 36,
   bundleData% "data/projection/dirARows.bin" 2 35⟩
theorem bookA_size : bookA.keys.size=35 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.bookA_size
