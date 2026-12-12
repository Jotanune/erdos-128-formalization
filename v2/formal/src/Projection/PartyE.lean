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
def actsE : Stabilizers := ⟨Even.perms,
  bundleData% "data/projection/party8start.bin" 4 411,
  bundleData% "data/projection/party8all.bin" 8 57411⟩
def partyE : Context 8 1 := ⟨book8,decode8,actsE,rootPerm1⟩
end
end L128.Bound23.Price.Projection

