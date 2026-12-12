import Operator.Uses
import Bound23.Terms.B3200
import Bound23.West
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
def bookB3200 : List Quote := ((values043 ++ (values044 ++ values045)) ++ (values046 ++ (values047 ++ values048)))
def linksB3200 : List Use := [⟨4,80000,true⟩,⟨5,120,false⟩,⟨5,40,true⟩,⟨6,120,false⟩,⟨6,40,true⟩,⟨7,120,false⟩,⟨7,40,true⟩,⟨8,120,false⟩,⟨8,40,true⟩,⟨9,120,false⟩,⟨9,40,true⟩,⟨10,120,false⟩,⟨10,40,true⟩,⟨11,120,false⟩,⟨11,40,true⟩,⟨12,120,false⟩,⟨12,40,true⟩,⟨13,120,false⟩,⟨13,40,true⟩,⟨14,120,false⟩,⟨14,40,true⟩,⟨15,120,false⟩,⟨15,40,true⟩,⟨16,120,false⟩,⟨16,40,true⟩,⟨17,120,false⟩,⟨17,40,true⟩,⟨18,120,false⟩,⟨18,40,true⟩,⟨19,120,false⟩,⟨19,40,true⟩,⟨20,120,false⟩,⟨20,40,true⟩,⟨21,120,false⟩,⟨21,40,true⟩,⟨22,120,false⟩,⟨22,40,true⟩,⟨23,120,false⟩,⟨23,40,true⟩,⟨24,120,false⟩,⟨24,40,true⟩,⟨25,120,false⟩,⟨25,40,true⟩,⟨26,120,false⟩,⟨26,40,true⟩,⟨27,120,false⟩,⟨27,40,true⟩,⟨28,1920,false⟩,⟨28,640,true⟩,⟨29,48,false⟩,⟨29,16,true⟩,⟨30,24,false⟩,⟨30,8,true⟩,⟨31,24,false⟩,⟨31,8,true⟩,⟨32,24,false⟩,⟨32,8,true⟩,⟨33,24,false⟩,⟨33,8,true⟩,⟨34,24,false⟩,⟨34,8,true⟩,⟨35,24,false⟩,⟨35,8,true⟩,⟨36,24,false⟩,⟨36,8,true⟩,⟨37,24,false⟩,⟨37,8,true⟩,⟨38,24,false⟩,⟨38,8,true⟩,⟨39,24,false⟩,⟨39,8,true⟩,⟨40,24,false⟩,⟨40,8,true⟩,⟨41,24,false⟩,⟨41,8,true⟩,⟨42,24,false⟩,⟨42,8,true⟩,⟨43,24,false⟩,⟨43,8,true⟩,⟨44,24,false⟩,⟨44,8,true⟩,⟨45,24,false⟩,⟨45,8,true⟩,⟨46,24,false⟩,⟨46,8,true⟩,⟨47,24,false⟩,⟨47,8,true⟩,⟨48,24,false⟩,⟨48,8,true⟩,⟨49,24,false⟩,⟨49,8,true⟩,⟨50,24,false⟩,⟨50,8,true⟩]
theorem ownedB3200 : Approved.{u} bookB3200 := (and_merge (and_merge paid043 (and_merge paid044 paid045)) (and_merge paid046 (and_merge paid047 paid048)))
theorem auditB3200 : Operator.test bookB3200.toArray .west West.slab
    (B3200.entries.filter (belongs West.slab)) linksB3200 = true := by native_decide
theorem paidB3200 : Covers.{u} West.slab B3200.entries :=
  use_all ownedB3200 auditB3200
#print axioms paidB3200
end L128.Bound23.Operator.Data
