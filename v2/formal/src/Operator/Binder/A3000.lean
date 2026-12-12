import Operator.Uses
import Bound23.Terms.A3000
import Bound23.Lower
import Operator.Data.C036
import Operator.Data.C037
import Operator.Data.C038
import Operator.Data.C039
import Operator.Data.C040
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookA3000 : List Quote := ((values036 ++ values037) ++ (values038 ++ (values039 ++ values040)))
def linksA3000 : List Use := [⟨8,4,false⟩,⟨8,4,true⟩,⟨9,4,false⟩,⟨9,4,true⟩,⟨10,8,false⟩,⟨10,8,true⟩,⟨11,128,false⟩,⟨11,128,true⟩,⟨12,4,false⟩,⟨12,4,true⟩,⟨13,4,false⟩,⟨13,4,true⟩,⟨14,4,false⟩,⟨14,4,true⟩,⟨15,8,false⟩,⟨15,8,true⟩,⟨16,8,false⟩,⟨16,8,true⟩,⟨17,4,false⟩,⟨17,4,true⟩,⟨18,80000,false⟩,⟨18,80000,true⟩,⟨19,16,false⟩,⟨19,16,true⟩,⟨20,4,false⟩,⟨20,4,true⟩,⟨21,4,false⟩,⟨21,4,true⟩,⟨22,4,false⟩,⟨22,4,true⟩,⟨23,8,false⟩,⟨23,8,true⟩,⟨24,8,false⟩,⟨24,8,true⟩,⟨25,8,false⟩,⟨25,8,true⟩,⟨26,4,false⟩,⟨26,4,true⟩,⟨27,8,false⟩,⟨27,8,true⟩,⟨28,16,false⟩,⟨28,16,true⟩,⟨29,64,false⟩,⟨29,64,true⟩,⟨30,4,false⟩,⟨30,4,true⟩,⟨31,64,false⟩,⟨31,64,true⟩,⟨32,4,false⟩,⟨32,4,true⟩,⟨33,4,false⟩,⟨33,4,true⟩,⟨34,4,false⟩,⟨34,4,true⟩,⟨35,4,false⟩,⟨35,4,true⟩,⟨36,4,false⟩,⟨36,4,true⟩,⟨37,4,false⟩,⟨37,4,true⟩,⟨38,4,false⟩,⟨38,4,true⟩,⟨39,4,false⟩,⟨39,4,true⟩,⟨40,4,false⟩,⟨40,4,true⟩,⟨41,4,false⟩,⟨41,4,true⟩,⟨42,4,false⟩,⟨42,4,true⟩,⟨43,64,false⟩,⟨43,64,true⟩,⟨44,4,false⟩,⟨44,8,true⟩,⟨45,4,false⟩,⟨45,4,true⟩,⟨46,4,false⟩,⟨46,4,true⟩,⟨47,4,false⟩,⟨47,4,true⟩,⟨48,4,false⟩,⟨48,4,true⟩,⟨49,4,false⟩,⟨49,4,true⟩,⟨50,4,false⟩,⟨50,4,true⟩,⟨51,4,false⟩,⟨51,4,true⟩,⟨52,4,false⟩,⟨52,4,true⟩,⟨53,4,false⟩,⟨53,4,true⟩,⟨54,4,false⟩,⟨54,4,true⟩,⟨55,4,false⟩,⟨55,4,true⟩,⟨56,4,false⟩,⟨56,4,true⟩,⟨57,4,false⟩,⟨57,4,true⟩]
theorem ownedA3000 : Approved.{u} bookA3000 := (and_merge (and_merge paid036 paid037) (and_merge paid038 (and_merge paid039 paid040)))
theorem auditA3000 : Operator.test bookA3000.toArray .quad Lower.slab
    (A3000.entries.filter (belongs Lower.slab)) linksA3000 = true := by native_decide
theorem paidA3000 : Covers.{u} Lower.slab A3000.entries :=
  use_all ownedA3000 auditA3000
#print axioms paidA3000
end L128.Bound23.Operator.Data
