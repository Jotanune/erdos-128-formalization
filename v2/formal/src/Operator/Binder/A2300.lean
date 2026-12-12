import Operator.Uses
import Bound23.Terms.A2300
import Bound23.Lower
import Operator.Data.C011
import Operator.Data.C012
import Operator.Data.C013
import Operator.Data.C014
import Operator.Data.C015
import Operator.Data.C016
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookA2300 : List Quote := ((values011 ++ (values012 ++ values013)) ++ (values014 ++ (values015 ++ values016)))
def linksA2300 : List Use := [⟨3,4,false⟩,⟨3,4,true⟩,⟨4,4,false⟩,⟨4,8,true⟩,⟨5,4,false⟩,⟨5,4,true⟩,⟨6,4,false⟩,⟨6,4,true⟩,⟨7,4,false⟩,⟨7,4,true⟩,⟨8,4,false⟩,⟨8,4,true⟩,⟨9,4,false⟩,⟨9,4,true⟩,⟨10,4,false⟩,⟨10,4,true⟩,⟨11,4,false⟩,⟨11,4,true⟩,⟨12,4,false⟩,⟨12,4,true⟩,⟨13,4,false⟩,⟨13,4,true⟩,⟨14,4,false⟩,⟨14,4,true⟩,⟨15,4,false⟩,⟨15,4,true⟩,⟨16,4,false⟩,⟨16,4,true⟩,⟨17,4,false⟩,⟨17,4,true⟩,⟨18,4,false⟩,⟨18,4,true⟩,⟨19,4,false⟩,⟨19,4,true⟩,⟨20,4,false⟩,⟨20,4,true⟩,⟨21,4,false⟩,⟨21,8,true⟩,⟨22,4,false⟩,⟨22,4,true⟩,⟨23,4,false⟩,⟨23,4,true⟩,⟨24,4,false⟩,⟨24,4,true⟩,⟨25,4,false⟩,⟨25,4,true⟩,⟨26,4,false⟩,⟨26,4,true⟩,⟨27,4,false⟩,⟨27,4,true⟩,⟨28,4,false⟩,⟨28,4,true⟩,⟨29,4,false⟩,⟨29,8,true⟩,⟨30,4,false⟩,⟨30,4,true⟩,⟨31,4,false⟩,⟨31,4,true⟩,⟨32,4,false⟩,⟨32,4,true⟩,⟨33,4,false⟩,⟨33,8,true⟩,⟨34,8,false⟩,⟨34,8,true⟩,⟨35,4,false⟩,⟨35,4,true⟩,⟨36,4,false⟩,⟨36,8,true⟩,⟨37,8,false⟩,⟨37,4,true⟩,⟨38,8,false⟩,⟨38,4,true⟩,⟨39,4,false⟩,⟨39,4,true⟩,⟨40,4,false⟩,⟨40,4,true⟩,⟨41,4,false⟩,⟨41,4,true⟩,⟨42,4,false⟩,⟨42,4,true⟩,⟨43,4,false⟩,⟨43,4,true⟩,⟨44,8,false⟩,⟨44,8,true⟩,⟨45,4,false⟩,⟨45,4,true⟩,⟨46,4,false⟩,⟨46,4,true⟩,⟨47,8,false⟩,⟨47,8,true⟩,⟨48,8,false⟩,⟨48,8,true⟩,⟨49,4,false⟩,⟨49,4,true⟩,⟨50,4,false⟩,⟨50,4,true⟩,⟨51,4,false⟩,⟨51,4,true⟩,⟨52,4,false⟩,⟨52,4,true⟩]
theorem ownedA2300 : Approved.{u} bookA2300 := (and_merge (and_merge paid011 (and_merge paid012 paid013)) (and_merge paid014 (and_merge paid015 paid016)))
theorem auditA2300 : Operator.test bookA2300.toArray .quad Lower.slab
    (A2300.entries.filter (belongs Lower.slab)) linksA2300 = true := by native_decide
theorem paidA2300 : Covers.{u} Lower.slab A2300.entries :=
  use_all ownedA2300 auditA2300
#print axioms paidA2300
end L128.Bound23.Operator.Data
