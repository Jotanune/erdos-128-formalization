import Operator.Uses
import Bound23.Terms.B2700
import Bound23.West
import Operator.Data.C027
import Operator.Data.C028
import Operator.Data.C029
import Operator.Data.C030
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookB2700 : List Quote := ((values027 ++ values028) ++ (values029 ++ values030))
def linksB2700 : List Use := [⟨1,8,true⟩,⟨2,24,false⟩,⟨2,8,true⟩,⟨3,24,false⟩,⟨3,8,true⟩,⟨4,24,false⟩,⟨4,8,true⟩,⟨5,24,false⟩,⟨5,8,true⟩,⟨6,24,false⟩,⟨6,8,true⟩,⟨7,24,false⟩,⟨7,8,true⟩,⟨8,24,false⟩,⟨8,8,true⟩,⟨9,24,false⟩,⟨9,8,true⟩,⟨10,24,false⟩,⟨10,8,true⟩,⟨11,24,false⟩,⟨11,8,true⟩,⟨12,24,false⟩,⟨12,8,true⟩,⟨13,24,false⟩,⟨13,8,true⟩,⟨14,24,false⟩,⟨14,8,true⟩,⟨15,48,false⟩,⟨15,16,true⟩,⟨16,24,false⟩,⟨16,8,true⟩,⟨17,24,false⟩,⟨17,8,true⟩,⟨18,24,false⟩,⟨18,8,true⟩,⟨19,24,false⟩,⟨19,8,true⟩,⟨20,24,false⟩,⟨20,8,true⟩,⟨21,24,false⟩,⟨21,8,true⟩,⟨22,24,false⟩,⟨22,8,true⟩,⟨23,24,false⟩,⟨23,8,true⟩,⟨24,24,false⟩,⟨24,8,true⟩,⟨25,24,false⟩,⟨25,8,true⟩,⟨26,24,false⟩,⟨26,8,true⟩,⟨27,24,false⟩,⟨27,8,true⟩,⟨28,24,false⟩,⟨28,8,true⟩,⟨29,24,false⟩,⟨29,8,true⟩,⟨30,24,false⟩,⟨30,8,true⟩,⟨31,24,false⟩,⟨31,8,true⟩,⟨32,48,false⟩,⟨32,16,true⟩,⟨33,48,false⟩,⟨33,16,true⟩,⟨34,48,false⟩,⟨34,16,true⟩,⟨35,24,false⟩,⟨35,8,true⟩,⟨36,48,false⟩,⟨36,16,true⟩,⟨37,48,false⟩,⟨37,16,true⟩,⟨38,24,false⟩,⟨38,8,true⟩,⟨39,240000,false⟩,⟨39,80000,true⟩,⟨40,120,false⟩,⟨40,40,true⟩,⟨41,120,false⟩,⟨41,40,true⟩,⟨42,120,false⟩,⟨42,40,true⟩,⟨43,120,false⟩,⟨43,40,true⟩,⟨44,120,false⟩,⟨44,40,true⟩,⟨45,120,false⟩,⟨45,40,true⟩,⟨46,120,false⟩,⟨46,40,true⟩,⟨47,240000,false⟩,⟨47,80000,true⟩,⟨48,120,false⟩,⟨48,40,true⟩,⟨49,120,false⟩,⟨49,40,true⟩,⟨50,120,false⟩,⟨50,40,true⟩,⟨51,120,false⟩]
theorem ownedB2700 : Approved.{u} bookB2700 := (and_merge (and_merge paid027 paid028) (and_merge paid029 paid030))
theorem auditB2700 : Operator.test bookB2700.toArray .west West.slab
    (B2700.entries.filter (belongs West.slab)) linksB2700 = true := by native_decide
theorem paidB2700 : Covers.{u} West.slab B2700.entries :=
  use_all ownedB2700 auditB2700
#print axioms paidB2700
end L128.Bound23.Operator.Data
