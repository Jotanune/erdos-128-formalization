import Operator.Uses
import Bound23.Terms.A2800
import Bound23.Lower
import Operator.Data.C030
import Operator.Data.C031
import Operator.Data.C032
import Operator.Data.C033
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookA2800 : List Quote := ((values030 ++ values031) ++ (values032 ++ values033))
def linksA2800 : List Use := [⟨3,4,false⟩,⟨3,4,true⟩,⟨4,80000,false⟩,⟨4,80000,true⟩,⟨5,4,false⟩,⟨5,4,true⟩,⟨6,4,false⟩,⟨6,4,true⟩,⟨7,4,false⟩,⟨7,4,true⟩,⟨8,4,false⟩,⟨8,4,true⟩,⟨9,8,false⟩,⟨9,8,true⟩,⟨10,4,false⟩,⟨10,4,true⟩,⟨11,4,false⟩,⟨11,4,true⟩,⟨12,4,false⟩,⟨12,4,true⟩,⟨13,64,false⟩,⟨13,64,true⟩,⟨14,16,false⟩,⟨14,16,true⟩,⟨15,4,false⟩,⟨15,4,true⟩,⟨16,4,false⟩,⟨16,4,true⟩,⟨17,16,false⟩,⟨17,16,true⟩,⟨18,8,false⟩,⟨18,8,true⟩,⟨19,4,false⟩,⟨19,4,true⟩,⟨20,4,false⟩,⟨20,4,true⟩,⟨21,4,false⟩,⟨21,4,true⟩,⟨22,4,false⟩,⟨22,4,true⟩,⟨23,4,false⟩,⟨23,4,true⟩,⟨24,4,false⟩,⟨24,4,true⟩,⟨25,4,false⟩,⟨25,4,true⟩,⟨26,4,false⟩,⟨26,4,true⟩,⟨27,4,false⟩,⟨27,4,true⟩,⟨28,4,false⟩,⟨28,4,true⟩,⟨29,4,false⟩,⟨29,4,true⟩,⟨30,4,false⟩,⟨30,4,true⟩,⟨31,4,false⟩,⟨31,4,true⟩,⟨32,8,false⟩,⟨32,8,true⟩,⟨33,8,false⟩,⟨33,8,true⟩,⟨34,4,false⟩,⟨34,4,true⟩,⟨35,4,false⟩,⟨35,4,true⟩,⟨36,22278349218750000000000000,false⟩,⟨36,22278349218750000000000000,true⟩,⟨37,231184707031250000000000,false⟩,⟨37,231184707031250000000000,true⟩,⟨38,13201721718750000000000000,false⟩,⟨38,13201721718750000000000000,true⟩,⟨39,66129896484375000000000000,false⟩,⟨39,66129896484375000000000000,true⟩,⟨40,8333649280000000000000000000,false⟩,⟨40,8333649280000000000000000000,true⟩,⟨41,194034704000000000000000000000,false⟩,⟨41,194034704000000000000000000000,true⟩,⟨42,847596269531250000000000,false⟩,⟨42,847596269531250000000000,true⟩,⟨43,204153312500000000000000,false⟩,⟨43,204153312500000000000000,true⟩,⟨44,110776552734375000000000,false⟩,⟨44,110776552734375000000000,true⟩,⟨45,6768318359375000000000000,false⟩,⟨45,6768318359375000000000000,true⟩,⟨46,20491309648437500000000000,false⟩,⟨46,20491309648437500000000000,true⟩,⟨47,244601640000000000000000000,false⟩,⟨47,244601640000000000000000000,true⟩,⟨48,34390085937500000000000000,false⟩,⟨48,34390085937500000000000000,true⟩,⟨49,465505859375000000000,false⟩,⟨49,465505859375000000000,true⟩,⟨50,41261656250000000000000,false⟩,⟨50,41261656250000000000000,true⟩,⟨51,1638200039062500000000000,false⟩,⟨51,1638200039062500000000000,true⟩,⟨52,253533691406250000000,false⟩,⟨52,253533691406250000000,true⟩]
theorem ownedA2800 : Approved.{u} bookA2800 := (and_merge (and_merge paid030 paid031) (and_merge paid032 paid033))
theorem auditA2800 : Operator.test bookA2800.toArray .quad Lower.slab
    (A2800.entries.filter (belongs Lower.slab)) linksA2800 = true := by native_decide
theorem paidA2800 : Covers.{u} Lower.slab A2800.entries :=
  use_all ownedA2800 auditA2800
#print axioms paidA2800
end L128.Bound23.Operator.Data
