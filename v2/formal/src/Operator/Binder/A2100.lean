import Operator.Uses
import Bound23.Terms.A2100
import Bound23.Lower
import Operator.Data.C000
import Operator.Data.C001
import Operator.Data.C002
import Operator.Data.C003
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookA2100 : List Quote := ((values000 ++ values001) ++ (values002 ++ values003))
def linksA2100 : List Use := [⟨0,8,false⟩,⟨0,8,true⟩,⟨1,4,false⟩,⟨1,4,true⟩,⟨2,4,false⟩,⟨2,4,true⟩,⟨3,4,false⟩,⟨3,4,true⟩,⟨4,4,false⟩,⟨4,4,true⟩,⟨5,8,false⟩,⟨5,8,true⟩,⟨6,4,false⟩,⟨6,4,true⟩,⟨7,4,false⟩,⟨7,4,true⟩,⟨8,4,false⟩,⟨8,4,true⟩,⟨9,4,false⟩,⟨9,4,true⟩,⟨10,4,false⟩,⟨10,4,true⟩,⟨11,4,false⟩,⟨11,4,true⟩,⟨12,4,false⟩,⟨12,4,true⟩,⟨13,4,false⟩,⟨13,4,true⟩,⟨14,4,false⟩,⟨14,4,true⟩,⟨15,4,false⟩,⟨15,4,true⟩,⟨16,4,false⟩,⟨16,8,true⟩,⟨17,4,false⟩,⟨17,4,true⟩,⟨18,4,false⟩,⟨18,4,true⟩,⟨19,4,false⟩,⟨19,4,true⟩,⟨20,4,false⟩,⟨20,4,true⟩,⟨21,4,false⟩,⟨21,4,true⟩,⟨22,4,false⟩,⟨22,4,true⟩,⟨23,4,false⟩,⟨23,8,true⟩,⟨24,4,false⟩,⟨24,8,true⟩,⟨25,4,false⟩,⟨25,4,true⟩,⟨26,4,false⟩,⟨26,8,true⟩,⟨27,4,false⟩,⟨27,4,true⟩,⟨28,4,false⟩,⟨28,4,true⟩,⟨29,8,false⟩,⟨29,8,true⟩,⟨30,8,false⟩,⟨30,4,true⟩,⟨31,4,false⟩,⟨31,4,true⟩,⟨32,4,false⟩,⟨32,4,true⟩,⟨33,4,false⟩,⟨33,4,true⟩,⟨34,4,false⟩,⟨34,4,true⟩,⟨35,4,false⟩,⟨35,4,true⟩,⟨36,4,false⟩,⟨36,4,true⟩,⟨37,4,false⟩,⟨37,4,true⟩]
theorem ownedA2100 : Approved.{u} bookA2100 := (and_merge (and_merge paid000 paid001) (and_merge paid002 paid003))
theorem auditA2100 : Operator.test bookA2100.toArray .quad Lower.slab
    (A2100.entries.filter (belongs Lower.slab)) linksA2100 = true := by native_decide
theorem paidA2100 : Covers.{u} Lower.slab A2100.entries :=
  use_all ownedA2100 auditA2100
#print axioms paidA2100
end L128.Bound23.Operator.Data
