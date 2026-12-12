import Bound23.SumAll
import Accord.Ready
import Accord.RowsA
import Accord.RowsB
import Accord.RowsC
import Accord.RowsD
import Accord.RowsE
import Accord.RowsF

/- A statement about the same graph and the same ledger as signed_sum.
The support rows are nonnegative, the signed links contribute exactly
zero, and the objective has its original sign and density factor. -/
namespace L128.Bound23.Lanes
open Erdos128 Host Universal Universal.Terminal Cover Accord
set_option maxHeartbeats 1500000

theorem support_inventory : programs.map (fun p => inventory p.rows) =
    [(1,231,76),(0,231,76),(0,154,38),(1,154,38),(1,154,38),(0,154,38)] := by
  simp only [programs,List.map_cons,List.map_nil,RowsA.counted,RowsB.counted,
    RowsC.counted,RowsD.counted,RowsE.counted,RowsF.counted]

theorem support_counts :
    (programs.map fun p => (inventory p.rows).1).sum = 3 ∧
    (programs.map fun p => (inventory p.rows).2.1).sum = 1078 ∧
    (programs.map fun p => (inventory p.rows).2.2).sum = 304 := by
  simp only [programs,List.map_cons,List.map_nil,RowsA.counted,RowsB.counted,
    RowsC.counted,RowsD.counted,RowsE.counted,RowsF.counted]
  decide

theorem support_charge {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w) {p : Program} (hp : p ∈ programs)
    (hr : Holds p.slab.active (density G w)) :
    (p.slab.a:ℝ) * density G w ≤
      ((p.rows.filter (fun x => decide (x.group < 3))).map (valueAt p.slab tf w)).sum := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact audit_sound archive_valid Lower.certified RowsA.checked tf hw hr
  · exact audit_sound archive_valid West.certified RowsB.checked tf hw hr
  · exact audit_sound archive_valid Central.certified RowsC.checked tf hw hr
  · exact audit_sound archive_valid UpperA.certified RowsD.checked tf hw hr
  · exact audit_sound archive_valid UpperB.certified RowsE.checked tf hw hr
  · exact audit_sound archive_valid Tail.certified RowsF.checked tf hw hr

end L128.Bound23.Lanes
#print axioms L128.Bound23.Lanes.support_inventory
#print axioms L128.Bound23.Lanes.support_counts
#print axioms L128.Bound23.Lanes.support_charge

