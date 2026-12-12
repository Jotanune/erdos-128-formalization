import Ramp.Location
import Bound23.Terms.E1700
import Bound23.UpperB
import Ramp.Data.C026
import Ramp.Data.C027
import Ramp.Data.C028
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookE1700 : List Quote := (values026 ++ (values027 ++ values028))
def linksE1700 : List Use := [⟨2,4,false⟩,⟨3,4,false⟩,⟨4,4,false⟩,⟨5,4,false⟩,⟨6,8,false⟩,⟨7,4,false⟩,⟨8,4,false⟩,⟨9,4,false⟩,⟨10,4,false⟩,⟨11,4,false⟩,⟨12,4,false⟩,⟨13,4,false⟩,⟨14,4,false⟩,⟨15,4,false⟩,⟨16,4,false⟩,⟨17,4,false⟩,⟨18,4,false⟩,⟨19,4,false⟩,⟨20,8,false⟩,⟨21,8,false⟩,⟨22,4,false⟩,⟨23,4,false⟩,⟨24,4,false⟩,⟨25,4,false⟩,⟨26,4,false⟩,⟨27,4,false⟩,⟨28,4,false⟩,⟨29,4,false⟩,⟨30,4,false⟩,⟨31,4,false⟩]
theorem ownedE1700 (bcl : Selection.Partitions.{u}) : Approved.{u} bookE1700 := (and_merge (paid026 bcl) (and_merge (paid027 bcl) (paid028 bcl)))
theorem auditE1700 : Operator.test bookE1700.toArray .line UpperB.slab
    (E1700.entries.filter (Ramp.belongs UpperB.slab)) linksE1700 = true := by native_decide
theorem paidE1700 (bcl : Selection.Partitions.{u}) : Ramp.Covers.{u} UpperB.slab E1700.entries :=
  use_all (ownedE1700 bcl) auditE1700
#print axioms paidE1700
end L128.Bound23.Ramp.Data
