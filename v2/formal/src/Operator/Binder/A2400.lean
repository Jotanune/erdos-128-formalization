import Operator.Uses
import Bound23.Terms.A2400
import Bound23.Lower
import Operator.Data.C016
import Operator.Data.C017
import Operator.Data.C018
import Operator.Data.C019
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookA2400 : List Quote := ((values016 ++ values017) ++ (values018 ++ values019))
def linksA2400 : List Use := [⟨2,8,false⟩,⟨2,8,true⟩,⟨3,4,false⟩,⟨3,4,true⟩,⟨4,4,false⟩,⟨4,4,true⟩,⟨5,8,false⟩,⟨5,8,true⟩,⟨6,4,false⟩,⟨6,4,true⟩,⟨7,4,false⟩,⟨7,4,true⟩,⟨8,4,false⟩,⟨8,4,true⟩,⟨9,4,false⟩,⟨9,4,true⟩,⟨10,4,false⟩,⟨10,8,true⟩,⟨11,4,false⟩,⟨11,4,true⟩,⟨12,4,false⟩,⟨12,4,true⟩,⟨13,4,false⟩,⟨13,4,true⟩,⟨14,4,false⟩,⟨14,4,true⟩,⟨15,64,false⟩,⟨15,64,true⟩,⟨16,4,false⟩,⟨16,4,true⟩,⟨17,4,false⟩,⟨17,4,true⟩,⟨18,4,false⟩,⟨18,4,true⟩,⟨19,16,false⟩,⟨19,16,true⟩,⟨20,64,false⟩,⟨20,64,true⟩,⟨21,16,false⟩,⟨21,8,true⟩,⟨22,16,false⟩,⟨22,8,true⟩,⟨23,16,false⟩,⟨23,32,true⟩,⟨24,8,false⟩,⟨24,8,true⟩,⟨25,4,false⟩,⟨25,8,true⟩,⟨26,4,false⟩,⟨26,4,true⟩,⟨27,4,false⟩,⟨27,4,true⟩,⟨28,8,false⟩,⟨28,8,true⟩,⟨29,4,false⟩,⟨29,4,true⟩,⟨30,4,false⟩,⟨30,4,true⟩,⟨31,4,false⟩,⟨31,4,true⟩,⟨32,4,false⟩,⟨32,4,true⟩,⟨33,4,false⟩,⟨33,4,true⟩,⟨34,4,false⟩,⟨34,4,true⟩,⟨35,4,false⟩,⟨35,4,true⟩,⟨36,4,false⟩,⟨36,4,true⟩,⟨37,4,false⟩,⟨37,4,true⟩,⟨38,4,false⟩,⟨38,4,true⟩,⟨39,4,false⟩,⟨39,4,true⟩,⟨40,8,false⟩,⟨40,4,true⟩,⟨41,8,false⟩,⟨41,4,true⟩,⟨42,4,false⟩,⟨42,4,true⟩,⟨43,4,false⟩,⟨43,4,true⟩,⟨44,4,false⟩,⟨44,4,true⟩,⟨45,4,false⟩,⟨45,4,true⟩,⟨46,4,false⟩,⟨46,4,true⟩,⟨47,4,false⟩,⟨47,4,true⟩,⟨48,4,false⟩,⟨48,4,true⟩,⟨49,4,false⟩,⟨49,4,true⟩,⟨50,4,false⟩,⟨50,4,true⟩,⟨51,4,false⟩,⟨51,4,true⟩]
theorem ownedA2400 : Approved.{u} bookA2400 := (and_merge (and_merge paid016 paid017) (and_merge paid018 paid019))
theorem auditA2400 : Operator.test bookA2400.toArray .quad Lower.slab
    (A2400.entries.filter (belongs Lower.slab)) linksA2400 = true := by native_decide
theorem paidA2400 : Covers.{u} Lower.slab A2400.entries :=
  use_all ownedA2400 auditA2400
#print axioms paidA2400
end L128.Bound23.Operator.Data
