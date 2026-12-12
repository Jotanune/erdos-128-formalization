import Operator.Uses
import Bound23.Terms.B2400
import Bound23.West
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
def bookB2400 : List Quote := ((values016 ++ values017) ++ (values018 ++ values019))
def linksB2400 : List Use := [⟨2,16,true⟩,⟨3,24,false⟩,⟨3,8,true⟩,⟨4,24,false⟩,⟨4,8,true⟩,⟨5,48,false⟩,⟨5,16,true⟩,⟨6,24,false⟩,⟨6,8,true⟩,⟨7,24,false⟩,⟨7,8,true⟩,⟨8,24,false⟩,⟨8,8,true⟩,⟨9,24,false⟩,⟨9,8,true⟩,⟨10,24,false⟩,⟨10,8,true⟩,⟨11,24,false⟩,⟨11,8,true⟩,⟨12,24,false⟩,⟨12,8,true⟩,⟨13,24,false⟩,⟨13,8,true⟩,⟨14,24,false⟩,⟨14,8,true⟩,⟨15,384,false⟩,⟨15,128,true⟩,⟨16,24,false⟩,⟨16,8,true⟩,⟨17,24,false⟩,⟨17,8,true⟩,⟨18,24,false⟩,⟨18,8,true⟩,⟨19,96,false⟩,⟨19,32,true⟩,⟨20,384,false⟩,⟨20,128,true⟩,⟨21,48,false⟩,⟨21,16,true⟩,⟨22,48,false⟩,⟨22,16,true⟩,⟨23,96,false⟩,⟨23,32,true⟩,⟨24,48,false⟩,⟨24,16,true⟩,⟨25,24,false⟩,⟨25,8,true⟩,⟨26,24,false⟩,⟨26,8,true⟩,⟨27,24,false⟩,⟨27,8,true⟩,⟨28,48,false⟩,⟨28,16,true⟩,⟨29,24,false⟩,⟨29,8,true⟩,⟨30,24,false⟩,⟨30,8,true⟩,⟨31,24,false⟩,⟨31,8,true⟩,⟨32,24,false⟩,⟨32,8,true⟩,⟨33,24,false⟩,⟨33,8,true⟩,⟨34,24,false⟩,⟨34,8,true⟩,⟨35,24,false⟩,⟨35,8,true⟩,⟨36,24,false⟩,⟨36,8,true⟩,⟨37,24,false⟩,⟨37,8,true⟩,⟨38,24,false⟩,⟨38,8,true⟩,⟨39,24,false⟩,⟨39,8,true⟩,⟨40,24,false⟩,⟨40,8,true⟩,⟨41,24,false⟩,⟨41,8,true⟩,⟨42,24,false⟩,⟨42,8,true⟩,⟨43,24,false⟩,⟨43,8,true⟩,⟨44,24,false⟩,⟨44,8,true⟩,⟨45,24,false⟩,⟨45,8,true⟩,⟨46,24,false⟩,⟨46,8,true⟩,⟨47,24,false⟩,⟨47,8,true⟩,⟨48,24,false⟩,⟨48,8,true⟩,⟨49,24,false⟩,⟨49,8,true⟩,⟨50,24,false⟩,⟨50,8,true⟩,⟨51,24,false⟩,⟨51,8,true⟩,⟨52,24,false⟩]
theorem ownedB2400 : Approved.{u} bookB2400 := (and_merge (and_merge paid016 paid017) (and_merge paid018 paid019))
theorem auditB2400 : Operator.test bookB2400.toArray .west West.slab
    (B2400.entries.filter (belongs West.slab)) linksB2400 = true := by native_decide
theorem paidB2400 : Covers.{u} West.slab B2400.entries :=
  use_all ownedB2400 auditB2400
#print axioms paidB2400
end L128.Bound23.Operator.Data
