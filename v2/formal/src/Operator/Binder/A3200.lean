import Operator.Uses
import Bound23.Terms.A3200
import Bound23.Lower
import Operator.Data.C043
import Operator.Data.C044
import Operator.Data.C045
import Operator.Data.C046
import Operator.Data.C047
import Operator.Data.C048
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookA3200 : List Quote := ((values043 ++ (values044 ++ values045)) ++ (values046 ++ (values047 ++ values048)))
def linksA3200 : List Use := [⟨4,40000,false⟩,⟨4,40000,true⟩,⟨5,4,false⟩,⟨5,4,true⟩,⟨6,4,false⟩,⟨6,4,true⟩,⟨7,4,false⟩,⟨7,4,true⟩,⟨8,4,false⟩,⟨8,4,true⟩,⟨9,4,false⟩,⟨9,4,true⟩,⟨10,4,false⟩,⟨10,4,true⟩,⟨11,4,false⟩,⟨11,4,true⟩,⟨12,4,false⟩,⟨12,4,true⟩,⟨13,4,false⟩,⟨13,4,true⟩,⟨14,4,false⟩,⟨14,4,true⟩,⟨15,4,false⟩,⟨15,4,true⟩,⟨16,4,false⟩,⟨16,4,true⟩,⟨17,4,false⟩,⟨17,4,true⟩,⟨18,4,false⟩,⟨18,4,true⟩,⟨19,4,false⟩,⟨19,4,true⟩,⟨20,4,false⟩,⟨20,4,true⟩,⟨21,4,false⟩,⟨21,4,true⟩,⟨22,4,false⟩,⟨22,4,true⟩,⟨23,4,false⟩,⟨23,4,true⟩,⟨24,4,false⟩,⟨24,4,true⟩,⟨25,4,false⟩,⟨25,4,true⟩,⟨26,4,false⟩,⟨26,4,true⟩,⟨27,4,false⟩,⟨27,4,true⟩,⟨28,64,false⟩,⟨28,64,true⟩,⟨29,8,false⟩,⟨29,8,true⟩,⟨30,4,false⟩,⟨30,4,true⟩,⟨31,4,false⟩,⟨31,4,true⟩,⟨32,4,false⟩,⟨32,4,true⟩,⟨33,4,false⟩,⟨33,4,true⟩,⟨34,4,false⟩,⟨34,4,true⟩,⟨35,4,false⟩,⟨35,4,true⟩,⟨36,4,false⟩,⟨36,4,true⟩,⟨37,4,false⟩,⟨37,4,true⟩,⟨38,4,false⟩,⟨38,4,true⟩,⟨39,4,false⟩,⟨39,4,true⟩,⟨40,4,false⟩,⟨40,4,true⟩,⟨41,4,false⟩,⟨41,4,true⟩,⟨42,4,false⟩,⟨42,4,true⟩,⟨43,4,false⟩,⟨43,4,true⟩,⟨44,4,false⟩,⟨44,4,true⟩,⟨45,4,false⟩,⟨45,4,true⟩,⟨46,4,false⟩,⟨46,4,true⟩,⟨47,4,false⟩,⟨47,4,true⟩,⟨48,4,false⟩,⟨48,4,true⟩,⟨49,4,false⟩,⟨49,4,true⟩,⟨50,4,false⟩,⟨50,4,true⟩]
theorem ownedA3200 : Approved.{u} bookA3200 := (and_merge (and_merge paid043 (and_merge paid044 paid045)) (and_merge paid046 (and_merge paid047 paid048)))
theorem auditA3200 : Operator.test bookA3200.toArray .quad Lower.slab
    (A3200.entries.filter (belongs Lower.slab)) linksA3200 = true := by native_decide
theorem paidA3200 : Covers.{u} Lower.slab A3200.entries :=
  use_all ownedA3200 auditA3200
#print axioms paidA3200
end L128.Bound23.Operator.Data
