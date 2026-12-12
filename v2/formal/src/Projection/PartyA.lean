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
def actsA : Stabilizers := ⟨rootPerm1,
  bundleData% "data/projection/party1start.bin" 4 2,
  bundleData% "data/projection/party1all.bin" 8 1⟩
def partyA : Context 1 4 := ⟨book1,decode1,actsA,rootPerm4⟩
end
end L128.Bound23.Price.Projection

