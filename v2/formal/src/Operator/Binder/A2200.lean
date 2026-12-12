import Operator.Uses
import Bound23.Terms.A2200
import Bound23.Lower
import Operator.Data.C003
import Operator.Data.C004
import Operator.Data.C005
import Operator.Data.C006
import Operator.Data.C007
import Operator.Data.C008
import Operator.Data.C009
import Operator.Data.C010
import Operator.Data.C011
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookA2200 : List Quote := (((values003 ++ values004) ++ (values005 ++ values006)) ++ ((values007 ++ values008) ++ (values009 ++ (values010 ++ values011))))
def linksA2200 : List Use := [⟨16,4,false⟩,⟨16,4,true⟩,⟨17,4,false⟩,⟨17,4,true⟩,⟨18,4,false⟩,⟨18,4,true⟩,⟨19,4,false⟩,⟨19,4,true⟩,⟨20,4,false⟩,⟨20,4,true⟩,⟨21,4,false⟩,⟨21,4,true⟩,⟨22,4,false⟩,⟨22,4,true⟩,⟨23,4,false⟩,⟨23,4,true⟩,⟨24,4,false⟩,⟨24,4,true⟩,⟨25,4,false⟩,⟨25,4,true⟩,⟨26,4,false⟩,⟨26,4,true⟩,⟨27,4,false⟩,⟨27,4,true⟩,⟨28,40000,false⟩,⟨28,40000,true⟩,⟨29,40000,false⟩,⟨29,40000,true⟩,⟨30,4,false⟩,⟨30,4,true⟩,⟨31,4,false⟩,⟨31,4,true⟩,⟨32,4,false⟩,⟨32,4,true⟩,⟨33,4,false⟩,⟨33,4,true⟩,⟨34,4,false⟩,⟨34,4,true⟩,⟨35,4,false⟩,⟨35,4,true⟩,⟨36,4,false⟩,⟨36,4,true⟩,⟨37,4,false⟩,⟨37,4,true⟩,⟨38,4,false⟩,⟨38,4,true⟩,⟨39,4,false⟩,⟨39,4,true⟩,⟨40,40000,false⟩,⟨40,40000,true⟩,⟨41,4,false⟩,⟨41,4,true⟩,⟨42,40000,false⟩,⟨42,40000,true⟩,⟨43,4,false⟩,⟨43,4,true⟩,⟨44,4,false⟩,⟨44,4,true⟩,⟨45,64,false⟩,⟨45,64,true⟩,⟨46,64,false⟩,⟨46,64,true⟩,⟨47,4,false⟩,⟨47,4,true⟩,⟨48,4,false⟩,⟨48,4,true⟩,⟨49,4,false⟩,⟨49,4,true⟩,⟨50,4,false⟩,⟨50,4,true⟩,⟨51,4,false⟩,⟨51,4,true⟩,⟨52,4,false⟩,⟨52,4,true⟩,⟨53,4,false⟩,⟨53,4,true⟩,⟨54,4,false⟩,⟨54,4,true⟩,⟨55,4,false⟩,⟨55,4,true⟩,⟨56,4,false⟩,⟨56,4,true⟩,⟨57,4,false⟩,⟨57,4,true⟩,⟨58,4,false⟩,⟨58,4,true⟩,⟨59,4,false⟩,⟨59,4,true⟩,⟨60,4,false⟩,⟨60,4,true⟩,⟨61,4,false⟩,⟨61,4,true⟩,⟨62,4,false⟩,⟨62,4,true⟩,⟨63,8,false⟩,⟨63,4,true⟩,⟨64,4,false⟩,⟨64,4,true⟩,⟨65,4,false⟩,⟨65,8,true⟩]
theorem ownedA2200 : Approved.{u} bookA2200 := (and_merge (and_merge (and_merge paid003 paid004) (and_merge paid005 paid006)) (and_merge (and_merge paid007 paid008) (and_merge paid009 (and_merge paid010 paid011))))
theorem auditA2200 : Operator.test bookA2200.toArray .quad Lower.slab
    (A2200.entries.filter (belongs Lower.slab)) linksA2200 = true := by native_decide
theorem paidA2200 : Covers.{u} Lower.slab A2200.entries :=
  use_all ownedA2200 auditA2200
#print axioms paidA2200
end L128.Bound23.Operator.Data
