import Projection.Census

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
def actsD : Stabilizers := ⟨rootPerm7,
  bundleData% "data/projection/party7start.bin" 4 108,
  bundleData% "data/projection/party7all.bin" 8 7559⟩
def partyD : Context 7 1 := ⟨book7,decode7,actsD,rootPerm1⟩
end
end L128.Bound23.Price.Projection

