import Projection.Check5.replay0
import Projection.Check5.replay1
import Projection.Check5.replay2
import Projection.Check5.replay3
import Projection.Check5.replay4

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
def proven5 := [row_five_0,row_five_1,row_five_2,row_five_3,row_five_4]
theorem laws5 {k : Small} (h : k ∈ proven5) [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ expect tf w start8 (fun i=>k.vector i) := by
  simp only [proven5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact Small.nonnegative tf hw ok_five_0 replay0
  · exact Small.nonnegative tf hw ok_five_1 replay1
  · exact Small.nonnegative tf hw ok_five_2 replay2
  · exact Small.nonnegative tf hw ok_five_3 replay3
  · exact Small.nonnegative tf hw ok_five_4 replay4
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.laws5
