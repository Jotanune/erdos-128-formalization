import Operator.Uses
import Bound23.Terms.A2500
import Bound23.Lower
import Operator.Data.C019
import Operator.Data.C020
import Operator.Data.C021
import Operator.Data.C022
import Operator.Data.C023
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookA2500 : List Quote := ((values019 ++ values020) ++ (values021 ++ (values022 ++ values023)))
def linksA2500 : List Use := [⟨14,4,false⟩,⟨14,4,true⟩,⟨15,4,false⟩,⟨15,4,true⟩,⟨16,4,false⟩,⟨16,4,true⟩,⟨17,4,false⟩,⟨17,4,true⟩,⟨18,4,false⟩,⟨18,4,true⟩,⟨19,4,false⟩,⟨19,4,true⟩,⟨20,4,false⟩,⟨20,4,true⟩,⟨21,4,false⟩,⟨21,4,true⟩,⟨22,4,false⟩,⟨22,4,true⟩,⟨23,40000,false⟩,⟨23,40000,true⟩,⟨24,4,false⟩,⟨24,4,true⟩,⟨25,80000,false⟩,⟨25,80000,true⟩,⟨26,4,false⟩,⟨26,4,true⟩,⟨27,80000,false⟩,⟨27,80000,true⟩,⟨28,4,false⟩,⟨28,4,true⟩,⟨29,4,false⟩,⟨29,4,true⟩,⟨30,4,false⟩,⟨30,4,true⟩,⟨31,4,false⟩,⟨31,4,true⟩,⟨32,16,false⟩,⟨32,16,true⟩,⟨33,16,false⟩,⟨33,16,true⟩,⟨34,80000,false⟩,⟨34,80000,true⟩,⟨35,4,false⟩,⟨35,4,true⟩,⟨36,4,false⟩,⟨36,4,true⟩,⟨37,4,false⟩,⟨37,4,true⟩,⟨38,4,false⟩,⟨38,4,true⟩,⟨39,4,false⟩,⟨39,4,true⟩,⟨40,4,false⟩,⟨40,4,true⟩,⟨41,4,false⟩,⟨41,4,true⟩,⟨42,4,false⟩,⟨42,4,true⟩,⟨43,40000,false⟩,⟨43,40000,true⟩,⟨44,4,false⟩,⟨44,4,true⟩,⟨45,4,false⟩,⟨45,4,true⟩,⟨46,4,false⟩,⟨46,4,true⟩,⟨47,4,false⟩,⟨47,4,true⟩,⟨48,4,false⟩,⟨48,4,true⟩,⟨49,4,false⟩,⟨49,4,true⟩,⟨50,8,false⟩,⟨50,8,true⟩,⟨51,4,false⟩,⟨51,4,true⟩,⟨52,8,false⟩,⟨52,8,true⟩,⟨53,16,false⟩,⟨53,16,true⟩,⟨54,4,false⟩,⟨54,4,true⟩,⟨55,4,false⟩,⟨55,4,true⟩,⟨56,4,false⟩,⟨56,4,true⟩,⟨57,4,false⟩,⟨57,4,true⟩,⟨58,8,false⟩,⟨58,8,true⟩,⟨59,4,false⟩,⟨59,4,true⟩,⟨60,4,false⟩,⟨60,4,true⟩,⟨61,4,false⟩,⟨61,4,true⟩,⟨62,4,false⟩,⟨62,4,true⟩,⟨63,4,false⟩,⟨63,4,true⟩]
theorem ownedA2500 : Approved.{u} bookA2500 := (and_merge (and_merge paid019 paid020) (and_merge paid021 (and_merge paid022 paid023)))
theorem auditA2500 : Operator.test bookA2500.toArray .quad Lower.slab
    (A2500.entries.filter (belongs Lower.slab)) linksA2500 = true := by native_decide
theorem paidA2500 : Covers.{u} Lower.slab A2500.entries :=
  use_all ownedA2500 auditA2500
#print axioms paidA2500
end L128.Bound23.Operator.Data
