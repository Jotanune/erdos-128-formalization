import Operator.Uses
import Bound23.Terms.B3100
import Bound23.West
import Operator.Data.C040
import Operator.Data.C041
import Operator.Data.C042
import Operator.Data.C043
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookB3100 : List Quote := ((values040 ++ values041) ++ (values042 ++ values043))
def linksB3100 : List Use := [⟨1,8,true⟩,⟨2,24,false⟩,⟨2,8,true⟩,⟨3,24,false⟩,⟨3,8,true⟩,⟨4,24,false⟩,⟨4,8,true⟩,⟨5,24,false⟩,⟨5,8,true⟩,⟨6,24,false⟩,⟨6,8,true⟩,⟨7,24,false⟩,⟨7,8,true⟩,⟨8,24,false⟩,⟨8,8,true⟩,⟨9,24,false⟩,⟨9,8,true⟩,⟨10,48,false⟩,⟨10,16,true⟩,⟨11,24,false⟩,⟨11,8,true⟩,⟨12,24,false⟩,⟨12,8,true⟩,⟨13,48,false⟩,⟨13,16,true⟩,⟨14,24,false⟩,⟨14,8,true⟩,⟨15,24,false⟩,⟨15,8,true⟩,⟨16,24,false⟩,⟨16,8,true⟩,⟨17,24,false⟩,⟨17,8,true⟩,⟨18,24,false⟩,⟨18,8,true⟩,⟨19,24,false⟩,⟨19,8,true⟩,⟨20,24,false⟩,⟨20,8,true⟩,⟨21,24,false⟩,⟨21,8,true⟩,⟨22,48,false⟩,⟨22,16,true⟩,⟨23,24,false⟩,⟨23,8,true⟩,⟨24,24,false⟩,⟨24,8,true⟩,⟨25,24,false⟩,⟨25,8,true⟩,⟨26,24,false⟩,⟨26,8,true⟩,⟨27,48,false⟩,⟨27,16,true⟩,⟨28,24,false⟩,⟨28,8,true⟩,⟨29,24,false⟩,⟨29,8,true⟩,⟨30,24,false⟩,⟨30,8,true⟩,⟨31,24,false⟩,⟨31,8,true⟩,⟨32,24,false⟩,⟨32,8,true⟩,⟨33,24,false⟩,⟨33,8,true⟩,⟨34,24,false⟩,⟨34,8,true⟩,⟨35,48,false⟩,⟨35,16,true⟩,⟨36,24,false⟩,⟨36,8,true⟩,⟨37,24,false⟩,⟨37,8,true⟩,⟨38,24,false⟩,⟨38,8,true⟩,⟨39,24,false⟩,⟨39,8,true⟩,⟨40,24,false⟩,⟨40,8,true⟩,⟨41,24,false⟩,⟨41,8,true⟩,⟨42,24,false⟩,⟨42,8,true⟩,⟨43,24,false⟩,⟨43,8,true⟩,⟨44,24,false⟩,⟨44,8,true⟩,⟨45,24,false⟩,⟨45,8,true⟩,⟨46,24,false⟩,⟨46,8,true⟩,⟨47,24,false⟩,⟨47,8,true⟩,⟨48,24,false⟩,⟨48,8,true⟩,⟨49,24,false⟩,⟨49,8,true⟩,⟨50,24,false⟩,⟨50,8,true⟩,⟨51,240000,false⟩]
theorem ownedB3100 : Approved.{u} bookB3100 := (and_merge (and_merge paid040 paid041) (and_merge paid042 paid043))
theorem auditB3100 : Operator.test bookB3100.toArray .west West.slab
    (B3100.entries.filter (belongs West.slab)) linksB3100 = true := by native_decide
theorem paidB3100 : Covers.{u} West.slab B3100.entries :=
  use_all ownedB3100 auditB3100
#print axioms paidB3100
end L128.Bound23.Operator.Data
