import Operator.Uses
import Bound23.Terms.B2500
import Bound23.West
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
def bookB2500 : List Quote := ((values019 ++ values020) ++ (values021 ++ (values022 ++ values023)))
def linksB2500 : List Use := [⟨14,8,true⟩,⟨15,24,false⟩,⟨15,8,true⟩,⟨16,24,false⟩,⟨16,8,true⟩,⟨17,24,false⟩,⟨17,8,true⟩,⟨18,24,false⟩,⟨18,8,true⟩,⟨19,24,false⟩,⟨19,8,true⟩,⟨20,24,false⟩,⟨20,8,true⟩,⟨21,24,false⟩,⟨21,8,true⟩,⟨22,24,false⟩,⟨22,8,true⟩,⟨23,240000,false⟩,⟨23,80000,true⟩,⟨24,120,false⟩,⟨24,40,true⟩,⟨25,480000,false⟩,⟨25,160000,true⟩,⟨26,120,false⟩,⟨26,40,true⟩,⟨27,480000,false⟩,⟨27,160000,true⟩,⟨28,120,false⟩,⟨28,40,true⟩,⟨29,120,false⟩,⟨29,40,true⟩,⟨30,120,false⟩,⟨30,40,true⟩,⟨31,120,false⟩,⟨31,40,true⟩,⟨32,480,false⟩,⟨32,160,true⟩,⟨33,480,false⟩,⟨33,160,true⟩,⟨34,480000,false⟩,⟨34,160000,true⟩,⟨35,120,false⟩,⟨35,40,true⟩,⟨36,120,false⟩,⟨36,40,true⟩,⟨37,120,false⟩,⟨37,40,true⟩,⟨38,120,false⟩,⟨38,40,true⟩,⟨39,120,false⟩,⟨39,40,true⟩,⟨40,120,false⟩,⟨40,40,true⟩,⟨41,120,false⟩,⟨41,40,true⟩,⟨42,120,false⟩,⟨42,40,true⟩,⟨43,240000,false⟩,⟨43,80000,true⟩,⟨44,120,false⟩,⟨44,40,true⟩,⟨45,120,false⟩,⟨45,40,true⟩,⟨46,120,false⟩,⟨46,40,true⟩,⟨47,120,false⟩,⟨47,40,true⟩,⟨48,120,false⟩,⟨48,40,true⟩,⟨49,120,false⟩,⟨49,40,true⟩,⟨50,240,false⟩,⟨50,80,true⟩,⟨51,120,false⟩,⟨51,40,true⟩,⟨52,240,false⟩,⟨52,80,true⟩,⟨53,480,false⟩,⟨53,160,true⟩,⟨54,120,false⟩,⟨54,40,true⟩,⟨55,120,false⟩,⟨55,40,true⟩,⟨56,120,false⟩,⟨56,40,true⟩,⟨57,120,false⟩,⟨57,40,true⟩,⟨58,240,false⟩,⟨58,80,true⟩,⟨59,120,false⟩,⟨59,40,true⟩,⟨60,120,false⟩,⟨60,40,true⟩,⟨61,120,false⟩,⟨61,40,true⟩,⟨62,120,false⟩,⟨62,40,true⟩,⟨63,120,false⟩,⟨63,40,true⟩,⟨64,120,false⟩]
theorem ownedB2500 : Approved.{u} bookB2500 := (and_merge (and_merge paid019 paid020) (and_merge paid021 (and_merge paid022 paid023)))
theorem auditB2500 : Operator.test bookB2500.toArray .west West.slab
    (B2500.entries.filter (belongs West.slab)) linksB2500 = true := by native_decide
theorem paidB2500 : Covers.{u} West.slab B2500.entries :=
  use_all ownedB2500 auditB2500
#print axioms paidB2500
end L128.Bound23.Operator.Data
