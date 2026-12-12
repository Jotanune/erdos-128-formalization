import Projection.Frames
import Projection.Fixed
import Projection.RevenueOdd
import Projection.RevenueNine
import Projection.RevenueTen
import Projection.RevenueReserve

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Lanes Universal Cover

/-- All 129 appearances. Every ordered sample includes repeated vertices.
There are no assumptions on prices, matrix signs, or marginal events. -/
theorem prices (bcl : Selection.Partitions.{u}) {p : Program} (hp : p∈programs) :
    Paid.{u} p.slab (p.rows.filter (belongs p.slab)) := by
  intro V _ G w tf hw ce hr x hx
  obtain ⟨hm,hk⟩:=List.mem_filter.mp hx
  have payRule (m : Mechanism) (he : mechanism p.slab x=m)
      (h : Paid.{u} p.slab (p.rows.filter (tagged m p.slab))) :
      0≤valueAt p.slab tf w x :=
    h tf hw ce hr x (List.mem_filter.mpr ⟨hm,decide_eq_true he⟩)
  cases he:mechanism p.slab x with
  | none=>exact ((of_decide_eq_true hk : mechanism p.slab x≠.none) he).elim
  | fixed=>exact payRule .fixed he (fixed hp)
  | affine=>exact payRule .affine he (affine hp)
  | odd=>exact payRule .odd he (odd hp)
  | nine=>exact payRule .nine he (nine bcl hp)
  | ten=>exact payRule .ten he (ten bcl hp)
  | reserve=>exact payRule .reserve he (reserve bcl hp)

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.prices
