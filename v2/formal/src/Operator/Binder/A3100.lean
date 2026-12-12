import Operator.Uses
import Bound23.Terms.A3100
import Bound23.Lower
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
def bookA3100 : List Quote := ((values040 ++ values041) ++ (values042 ++ values043))
def linksA3100 : List Use := [⟨1,4,false⟩,⟨1,4,true⟩,⟨2,4,false⟩,⟨2,4,true⟩,⟨3,8,false⟩,⟨3,4,true⟩,⟨4,4,false⟩,⟨4,8,true⟩,⟨5,4,false⟩,⟨5,8,true⟩,⟨6,4,false⟩,⟨6,4,true⟩,⟨7,4,false⟩,⟨7,4,true⟩,⟨8,4,false⟩,⟨8,4,true⟩,⟨9,4,false⟩,⟨9,4,true⟩,⟨10,8,false⟩,⟨10,8,true⟩,⟨11,4,false⟩,⟨11,4,true⟩,⟨12,4,false⟩,⟨12,4,true⟩,⟨13,8,false⟩,⟨13,8,true⟩,⟨14,4,false⟩,⟨14,4,true⟩,⟨15,4,false⟩,⟨15,4,true⟩,⟨16,4,false⟩,⟨16,4,true⟩,⟨17,4,false⟩,⟨17,4,true⟩,⟨18,4,false⟩,⟨18,4,true⟩,⟨19,4,false⟩,⟨19,4,true⟩,⟨20,4,false⟩,⟨20,8,true⟩,⟨21,4,false⟩,⟨21,4,true⟩,⟨22,8,false⟩,⟨22,8,true⟩,⟨23,4,false⟩,⟨23,4,true⟩,⟨24,4,false⟩,⟨24,4,true⟩,⟨25,8,false⟩,⟨25,4,true⟩,⟨26,8,false⟩,⟨26,4,true⟩,⟨27,8,false⟩,⟨27,8,true⟩,⟨28,4,false⟩,⟨28,4,true⟩,⟨29,4,false⟩,⟨29,4,true⟩,⟨30,4,false⟩,⟨30,4,true⟩,⟨31,4,false⟩,⟨31,8,true⟩,⟨32,8,false⟩,⟨32,4,true⟩,⟨33,4,false⟩,⟨33,8,true⟩,⟨34,4,false⟩,⟨34,8,true⟩,⟨35,8,false⟩,⟨35,8,true⟩,⟨36,4,false⟩,⟨36,4,true⟩,⟨37,4,false⟩,⟨37,4,true⟩,⟨38,4,false⟩,⟨38,4,true⟩,⟨39,4,false⟩,⟨39,4,true⟩,⟨40,4,false⟩,⟨40,4,true⟩,⟨41,4,false⟩,⟨41,4,true⟩,⟨42,4,false⟩,⟨42,4,true⟩,⟨43,4,false⟩,⟨43,4,true⟩,⟨44,4,false⟩,⟨44,4,true⟩,⟨45,4,false⟩,⟨45,4,true⟩,⟨46,4,false⟩,⟨46,4,true⟩,⟨47,4,false⟩,⟨47,4,true⟩,⟨48,4,false⟩,⟨48,4,true⟩,⟨49,4,false⟩,⟨49,4,true⟩,⟨50,4,false⟩,⟨50,4,true⟩]
theorem ownedA3100 : Approved.{u} bookA3100 := (and_merge (and_merge paid040 paid041) (and_merge paid042 paid043))
theorem auditA3100 : Operator.test bookA3100.toArray .quad Lower.slab
    (A3100.entries.filter (belongs Lower.slab)) linksA3100 = true := by native_decide
theorem paidA3100 : Covers.{u} Lower.slab A3100.entries :=
  use_all ownedA3100 auditA3100
#print axioms paidA3100
end L128.Bound23.Operator.Data
