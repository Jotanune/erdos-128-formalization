import Projection.Letters.a
import Projection.Letters.b
import Projection.Letters.c
import Projection.Letters.d
import Projection.Letters.e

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
def nomination (i : ℕ) :=
  if i=45 then letter_a else if i=46 then letter_b else if i=47 then letter_c
  else if i=48 then letter_d else letter_e
theorem all_nine : checks .nine (Nine.claim nomination)=true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.all_nine
