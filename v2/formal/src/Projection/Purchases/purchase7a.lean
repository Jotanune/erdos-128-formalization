import Projection.Shops.purchase7a
import Projection.ProvedD
import Projection.Promissory
import Projection.Linked.purchase7a0
import Projection.Linked.purchase7a1
import Projection.Linked.purchase7a2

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
theorem paid_purchase7a [Fintype V] (bcl : Selection.Partitions.{u}) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : Sale.During (density G w)) :
    0 ≤ expect tf w level9
      (fun i=>(panelBlend host_purchase7a0 host_purchase7a1 host_purchase7a2 i).eval (Sale.time (density G w))) :=
  Hinge.Market.full (p:=sale_purchase7a) (q:=chartD) bcl
    ⟨tf,hw,ce,by linarith only [hr.2]⟩ level9 settledD rfl sold_purchase7a
    linked_purchase7a0 linked_purchase7a1 linked_purchase7a2 (Sale.window hr) rfl
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_purchase7a
