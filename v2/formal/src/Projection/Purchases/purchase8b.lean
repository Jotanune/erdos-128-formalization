import Projection.Combination
import Projection.ProvedE
import Projection.Shops.purchase8b
import Projection.Linked.purchase8b0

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
theorem purchases_b [Fintype V] (bcl : Selection.Partitions.{u}) (s : Scope G w)
    (h : density G w≤3197/10000) :
    0 ≤ expect s.tf w level10 (fun i=>(integerAt buyb i:ℝ)) :=
  Hinge.Market.direct (p:=sale_purchase8b) (q:=chartE)
    bcl s level10 provedE rfl sold_purchase8b linked_purchase8b0 (by
      refine ⟨le_rfl,by norm_num,?_⟩
      norm_num; linarith only [h])
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.purchases_b
