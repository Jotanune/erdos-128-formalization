import Projection.TenCosta
import Projection.TenCostb
import Projection.Purchases.purchase8a
import Projection.Purchases.purchase8b
import Projection.Benefits.ten8a
import Projection.Benefits.ten8b
import Projection.Double4
import Projection.Double6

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
open Universal Lanes Curve.Reserve

theorem upper_west [Fintype V] (bcl : Selection.Partitions.{u}) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w (23/1000)) (hr : density G w≤59/200) :
    Affine.Good tf w line_a :=
  tenLine tf hw direct_a (paid4 verified4 tf hw).1 (paid6 verified6 tf hw).1
    (paid_ten8a tf hw) (purchases_a bcl (G:=G) (w:=w) ⟨tf,hw,ce,by linarith only [hr]⟩ hr)

theorem upper_central [Fintype V] (bcl : Selection.Partitions.{u}) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w (23/1000)) (hr : density G w≤3197/10000) :
    Affine.Good tf w line_b :=
  tenLine tf hw direct_b (paid4 verified4 tf hw).2 (paid6 verified6 tf hw).2
    (paid_ten8b tf hw) (purchases_b bcl (G:=G) (w:=w) ⟨tf,hw,ce,hr⟩ hr)

theorem ten (bcl : Selection.Partitions.{u}) {p : Program} (hp : p∈programs) :
    Paid.{u} p.slab (p.rows.filter (tagged .ten p.slab)) :=
  PairLines.paid entered (fun tf hw=>upper_central bcl tf hw)
    (fun tf hw=>upper_west bcl tf hw) hp
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.upper_west
#print axioms L128.Bound23.Price.Projection.upper_central
#print axioms L128.Bound23.Price.Projection.ten
