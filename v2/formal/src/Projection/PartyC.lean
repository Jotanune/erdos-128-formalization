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
def actsC : Stabilizers := ⟨rootPerm5,
  bundleData% "data/projection/party5start.bin" 4 15,
  bundleData% "data/projection/party5all.bin" 8 216⟩
def partyC : Context 5 2 := ⟨book5,decode5,actsC,rootPerm2⟩
end
end L128.Bound23.Price.Projection

