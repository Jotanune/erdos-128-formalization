import Projection.Combination
import Projection.ProvedE
import Projection.Shops.purchase8a
import Projection.Linked.purchase8a0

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
open Universal Curve.Reserve
theorem purchases_a [Fintype V] (bcl : Selection.Partitions.{u}) (s : Scope G w)
    (h : density G w≤59/200) :
    0 ≤ expect s.tf w level10 (fun i=>(integerAt buya i:ℝ)) :=
  Hinge.Market.direct (p:=sale_purchase8a) (q:=chartE)
    bcl s level10 provedE rfl sold_purchase8a linked_purchase8a0 (by
      refine ⟨le_rfl,by norm_num,?_⟩
      norm_num; linarith only [h])
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.purchases_a
