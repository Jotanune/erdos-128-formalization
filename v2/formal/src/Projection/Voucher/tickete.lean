import Projection.Linked.tickete0
import Projection.Linked.tickete1
import Projection.Linked.tickete2
import Projection.ProvedC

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
open Universal
theorem paid_tickete [Fintype V] (bcl : Selection.Partitions.{u}) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : Sale.During (density G w)) :
    0 ≤ expect tf w level9
      (fun i=>(panelBlend host_tickete0 host_tickete1 host_tickete2 i).eval (Sale.time (density G w))) :=
  Schedule.mix_paid (q:=chartC) (p:=tickete) provedC
    linked_tickete0 linked_tickete1 linked_tickete2 tf hw level9
    (Sale.secure bcl tf hw ce hr requests_tickete)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_tickete
