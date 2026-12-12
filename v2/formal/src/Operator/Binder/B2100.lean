import Operator.Uses
import Bound23.Terms.B2100
import Bound23.West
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
def bookB2100 : List Quote := ((values000 ++ values001) ++ (values002 ++ values003))
def linksB2100 : List Use := [⟨0,48,false⟩,⟨0,16,true⟩,⟨1,24,false⟩,⟨1,8,true⟩,⟨2,24,false⟩,⟨2,8,true⟩,⟨3,24,false⟩,⟨3,8,true⟩,⟨4,24,false⟩,⟨4,8,true⟩,⟨5,48,false⟩,⟨5,16,true⟩,⟨6,24,false⟩,⟨6,8,true⟩,⟨7,24,false⟩,⟨7,8,true⟩,⟨8,24,false⟩,⟨8,8,true⟩,⟨9,24,false⟩,⟨9,8,true⟩,⟨10,24,false⟩,⟨10,8,true⟩,⟨11,24,false⟩,⟨11,8,true⟩,⟨12,24,false⟩,⟨12,8,true⟩,⟨13,24,false⟩,⟨13,8,true⟩,⟨14,24,false⟩,⟨14,8,true⟩,⟨15,24,false⟩,⟨15,8,true⟩,⟨16,24,false⟩,⟨16,8,true⟩,⟨17,24,false⟩,⟨17,8,true⟩,⟨18,24,false⟩,⟨18,8,true⟩,⟨19,24,false⟩,⟨19,8,true⟩,⟨20,24,false⟩,⟨20,8,true⟩,⟨21,24,false⟩,⟨21,8,true⟩,⟨22,24,false⟩,⟨22,8,true⟩,⟨23,24,false⟩,⟨23,8,true⟩,⟨24,24,false⟩,⟨24,8,true⟩,⟨25,24,false⟩,⟨25,8,true⟩,⟨26,24,false⟩,⟨26,8,true⟩,⟨27,24,false⟩,⟨27,8,true⟩,⟨28,24,false⟩,⟨28,8,true⟩,⟨29,48,false⟩,⟨29,16,true⟩,⟨30,24,false⟩,⟨30,8,true⟩,⟨31,24,false⟩,⟨31,8,true⟩,⟨32,24,false⟩,⟨32,8,true⟩,⟨33,24,false⟩,⟨33,8,true⟩,⟨34,24,false⟩,⟨34,8,true⟩,⟨35,24,false⟩,⟨35,8,true⟩,⟨36,24,false⟩,⟨36,8,true⟩,⟨37,24,false⟩,⟨37,8,true⟩,⟨38,24,false⟩]
theorem ownedB2100 : Approved.{u} bookB2100 := (and_merge (and_merge paid000 paid001) (and_merge paid002 paid003))
theorem auditB2100 : Operator.test bookB2100.toArray .west West.slab
    (B2100.entries.filter (belongs West.slab)) linksB2100 = true := by native_decide
theorem paidB2100 : Covers.{u} West.slab B2100.entries :=
  use_all ownedB2100 auditB2100
#print axioms paidB2100
end L128.Bound23.Operator.Data
