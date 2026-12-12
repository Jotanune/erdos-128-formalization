import Bound23.OwnLow
import Bound23.OwnWest
import Bound23.OwnEast
namespace L128.Bound23.Price
open Lanes
set_option maxHeartbeats 1000000
set_option maxRecDepth 262144
set_option Elab.async false

theorem disjoint : programs.all classified = true := by
  simp only [programs,List.all_cons,List.all_nil,ownsA,ownsB,ownsC,ownsD,ownsE,ownsF,Bool.and_self]
  
theorem once {p : Program} (hp : p ∈ programs) {x : Lanes.Term} (hx : x ∈ p.rows) :
    x.group < 5 ∧ matchCount p.slab x = if x.group=4 then 1 else 0 := by
  have h := List.all_eq_true.mp (show p.rows.all (unique p.slab)=true from
     List.all_eq_true.mp disjoint p hp) x hx
  simpa only [unique,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using h

end L128.Bound23.Price
#print axioms L128.Bound23.Price.once
