import Operator.Uses
import Bound23.Terms.B2200
import Bound23.West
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
def bookB2200 : List Quote := (((values003 ++ values004) ++ (values005 ++ values006)) ++ ((values007 ++ values008) ++ (values009 ++ (values010 ++ values011))))
def linksB2200 : List Use := [⟨16,8,true⟩,⟨17,24,false⟩,⟨17,8,true⟩,⟨18,24,false⟩,⟨18,8,true⟩,⟨19,24,false⟩,⟨19,8,true⟩,⟨20,24,false⟩,⟨20,8,true⟩,⟨21,24,false⟩,⟨21,8,true⟩,⟨22,24,false⟩,⟨22,8,true⟩,⟨23,24,false⟩,⟨23,8,true⟩,⟨24,24,false⟩,⟨24,8,true⟩,⟨25,24,false⟩,⟨25,8,true⟩,⟨26,24,false⟩,⟨26,8,true⟩,⟨27,24,false⟩,⟨27,8,true⟩,⟨28,240000,false⟩,⟨28,80000,true⟩,⟨29,240000,false⟩,⟨29,80000,true⟩,⟨30,120,false⟩,⟨30,40,true⟩,⟨31,120,false⟩,⟨31,40,true⟩,⟨32,120,false⟩,⟨32,40,true⟩,⟨33,120,false⟩,⟨33,40,true⟩,⟨34,120,false⟩,⟨34,40,true⟩,⟨35,120,false⟩,⟨35,40,true⟩,⟨36,120,false⟩,⟨36,40,true⟩,⟨37,120,false⟩,⟨37,40,true⟩,⟨38,120,false⟩,⟨38,40,true⟩,⟨39,120,false⟩,⟨39,40,true⟩,⟨40,240000,false⟩,⟨40,80000,true⟩,⟨41,120,false⟩,⟨41,40,true⟩,⟨42,240000,false⟩,⟨42,80000,true⟩,⟨43,120,false⟩,⟨43,40,true⟩,⟨44,120,false⟩,⟨44,40,true⟩,⟨45,1920,false⟩,⟨45,640,true⟩,⟨46,1920,false⟩,⟨46,640,true⟩,⟨47,120,false⟩,⟨47,40,true⟩,⟨48,120,false⟩,⟨48,40,true⟩,⟨49,120,false⟩,⟨49,40,true⟩,⟨50,24,false⟩,⟨50,8,true⟩,⟨51,24,false⟩,⟨51,8,true⟩,⟨52,24,false⟩,⟨52,8,true⟩,⟨53,24,false⟩,⟨53,8,true⟩,⟨54,24,false⟩,⟨54,8,true⟩,⟨55,24,false⟩,⟨55,8,true⟩,⟨56,24,false⟩,⟨56,8,true⟩,⟨57,24,false⟩,⟨57,8,true⟩,⟨58,24,false⟩,⟨58,8,true⟩,⟨59,24,false⟩,⟨59,8,true⟩,⟨60,24,false⟩,⟨60,8,true⟩,⟨61,24,false⟩,⟨61,8,true⟩,⟨62,24,false⟩,⟨62,8,true⟩,⟨63,24,false⟩,⟨63,8,true⟩,⟨64,24,false⟩,⟨64,8,true⟩,⟨65,24,false⟩,⟨65,8,true⟩,⟨66,24,false⟩]
theorem ownedB2200 : Approved.{u} bookB2200 := (and_merge (and_merge (and_merge paid003 paid004) (and_merge paid005 paid006)) (and_merge (and_merge paid007 paid008) (and_merge paid009 (and_merge paid010 paid011))))
theorem auditB2200 : Operator.test bookB2200.toArray .west West.slab
    (B2200.entries.filter (belongs West.slab)) linksB2200 = true := by native_decide
theorem paidB2200 : Covers.{u} West.slab B2200.entries :=
  use_all ownedB2200 auditB2200
#print axioms paidB2200
end L128.Bound23.Operator.Data
