import Operator.Uses
import Bound23.Terms.B2300
import Bound23.West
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
def bookB2300 : List Quote := ((values011 ++ (values012 ++ values013)) ++ (values014 ++ (values015 ++ values016)))
def linksB2300 : List Use := [⟨3,8,true⟩,⟨4,24,false⟩,⟨4,8,true⟩,⟨5,24,false⟩,⟨5,8,true⟩,⟨6,24,false⟩,⟨6,8,true⟩,⟨7,24,false⟩,⟨7,8,true⟩,⟨8,24,false⟩,⟨8,8,true⟩,⟨9,24,false⟩,⟨9,8,true⟩,⟨10,24,false⟩,⟨10,8,true⟩,⟨11,24,false⟩,⟨11,8,true⟩,⟨12,24,false⟩,⟨12,8,true⟩,⟨13,24,false⟩,⟨13,8,true⟩,⟨14,24,false⟩,⟨14,8,true⟩,⟨15,24,false⟩,⟨15,8,true⟩,⟨16,24,false⟩,⟨16,8,true⟩,⟨17,24,false⟩,⟨17,8,true⟩,⟨18,24,false⟩,⟨18,8,true⟩,⟨19,24,false⟩,⟨19,8,true⟩,⟨20,24,false⟩,⟨20,8,true⟩,⟨21,24,false⟩,⟨21,8,true⟩,⟨22,24,false⟩,⟨22,8,true⟩,⟨23,24,false⟩,⟨23,8,true⟩,⟨24,24,false⟩,⟨24,8,true⟩,⟨25,24,false⟩,⟨25,8,true⟩,⟨26,24,false⟩,⟨26,8,true⟩,⟨27,24,false⟩,⟨27,8,true⟩,⟨28,24,false⟩,⟨28,8,true⟩,⟨29,24,false⟩,⟨29,8,true⟩,⟨30,24,false⟩,⟨30,8,true⟩,⟨31,24,false⟩,⟨31,8,true⟩,⟨32,24,false⟩,⟨32,8,true⟩,⟨33,24,false⟩,⟨33,8,true⟩,⟨34,48,false⟩,⟨34,16,true⟩,⟨35,24,false⟩,⟨35,8,true⟩,⟨36,24,false⟩,⟨36,8,true⟩,⟨37,24,false⟩,⟨37,8,true⟩,⟨38,24,false⟩,⟨38,8,true⟩,⟨39,24,false⟩,⟨39,8,true⟩,⟨40,24,false⟩,⟨40,8,true⟩,⟨41,24,false⟩,⟨41,8,true⟩,⟨42,24,false⟩,⟨42,8,true⟩,⟨43,24,false⟩,⟨43,8,true⟩,⟨44,48,false⟩,⟨44,16,true⟩,⟨45,24,false⟩,⟨45,8,true⟩,⟨46,24,false⟩,⟨46,8,true⟩,⟨47,48,false⟩,⟨47,16,true⟩,⟨48,48,false⟩,⟨48,16,true⟩,⟨49,24,false⟩,⟨49,8,true⟩,⟨50,24,false⟩,⟨50,8,true⟩,⟨51,24,false⟩,⟨51,8,true⟩,⟨52,24,false⟩,⟨52,8,true⟩,⟨53,48,false⟩]
theorem ownedB2300 : Approved.{u} bookB2300 := (and_merge (and_merge paid011 (and_merge paid012 paid013)) (and_merge paid014 (and_merge paid015 paid016)))
theorem auditB2300 : Operator.test bookB2300.toArray .west West.slab
    (B2300.entries.filter (belongs West.slab)) linksB2300 = true := by native_decide
theorem paidB2300 : Covers.{u} West.slab B2300.entries :=
  use_all ownedB2300 auditB2300
#print axioms paidB2300
end L128.Bound23.Operator.Data
