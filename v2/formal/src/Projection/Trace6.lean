import Projection.Dual
import Projection.Pair6
import Projection.Colour6
import Projection.CheckedM
import Projection.Grids.ok_ten6_0
import Projection.Grids.ok_ten6_1

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


def pair6 : Parallel :=
  ⟨ten6_0,ten6_1,marked6,fun i=>tie 6 2 book8 palette6 (pivotM i),totals6a,totals6b⟩
def check6 := check pair6
def trace6 := Compiled pair6

theorem paid6 (h : trace6 0 12172) [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ expect tf w level10 (fun i=>(totals6a[i]?.getD 0:ℝ)) ∧
    0 ≤ expect tf w level10 (fun i=>(totals6b[i]?.getD 0:ℝ)) := by
  have hc : Located 8 book8 h10 frame811 pivotM 0 h10.size := by
    rw [size10]; exact Witnessed.located provedM
  exact coupled tf hw level10 marks6 mirrored6 hc seen6 ok_ten6_0 ok_ten6_1 size10 h

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid6
