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
def actsB : Stabilizers := ⟨rootPerm3,
  bundleData% "data/projection/party3start.bin" 4 4,
  bundleData% "data/projection/party3all.bin" 8 10⟩
def partyB : Context 3 3 := ⟨book3,decode3,actsB,rootPerm3⟩
end
end L128.Bound23.Price.Projection

