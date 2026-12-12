import Projection.Dual
import Projection.Pair4
import Projection.Colour4
import Projection.CheckedT
import Projection.Grids.ok_ten4_0
import Projection.Grids.ok_ten4_1

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


def pair4 : Parallel :=
  ⟨ten4_0,ten4_1,marked4,fun i=>tie 4 3 book7 palette4 (pivotT i),totals4a,totals4b⟩
def check4 := check pair4
def trace4 := Compiled pair4

theorem paid4 (h : trace4 0 12172) [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ expect tf w level10 (fun i=>(totals4a[i]?.getD 0:ℝ)) ∧
    0 ≤ expect tf w level10 (fun i=>(totals4b[i]?.getD 0:ℝ)) := by
  have hc : Located 7 book7 h10 frame730 pivotT 0 h10.size := by
    rw [size10]; exact provedT
  exact coupled tf hw level10 marks4 mirrored4 hc seen4 ok_ten4_0 ok_ten4_1 size10 h

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid4
