import Operator.Uses
import Bound23.Terms.B3000
import Bound23.West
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
def bookB3000 : List Quote := ((values036 ++ values037) ++ (values038 ++ (values039 ++ values040)))
def linksB3000 : List Use := [⟨8,40,true⟩,⟨9,120,false⟩,⟨9,40,true⟩,⟨10,240,false⟩,⟨10,80,true⟩,⟨11,3840,false⟩,⟨11,1280,true⟩,⟨12,120,false⟩,⟨12,40,true⟩,⟨13,120,false⟩,⟨13,40,true⟩,⟨14,120,false⟩,⟨14,40,true⟩,⟨15,240,false⟩,⟨15,80,true⟩,⟨16,240,false⟩,⟨16,80,true⟩,⟨17,120,false⟩,⟨17,40,true⟩,⟨18,480000,false⟩,⟨18,160000,true⟩,⟨19,480,false⟩,⟨19,160,true⟩,⟨20,120,false⟩,⟨20,40,true⟩,⟨21,120,false⟩,⟨21,40,true⟩,⟨22,120,false⟩,⟨22,40,true⟩,⟨23,240,false⟩,⟨23,80,true⟩,⟨24,240,false⟩,⟨24,80,true⟩,⟨25,240,false⟩,⟨25,80,true⟩,⟨26,120,false⟩,⟨26,40,true⟩,⟨27,240,false⟩,⟨27,80,true⟩,⟨28,480,false⟩,⟨28,160,true⟩,⟨29,1920,false⟩,⟨29,640,true⟩,⟨30,120,false⟩,⟨30,40,true⟩,⟨31,1920,false⟩,⟨31,640,true⟩,⟨32,120,false⟩,⟨32,40,true⟩,⟨33,120,false⟩,⟨33,40,true⟩,⟨34,120,false⟩,⟨34,40,true⟩,⟨35,120,false⟩,⟨35,40,true⟩,⟨36,120,false⟩,⟨36,40,true⟩,⟨37,120,false⟩,⟨37,40,true⟩,⟨38,120,false⟩,⟨38,40,true⟩,⟨39,120,false⟩,⟨39,40,true⟩,⟨40,120,false⟩,⟨40,40,true⟩,⟨41,120,false⟩,⟨41,40,true⟩,⟨42,120,false⟩,⟨42,40,true⟩,⟨43,1920,false⟩,⟨43,640,true⟩,⟨44,24,false⟩,⟨44,8,true⟩,⟨45,24,false⟩,⟨45,8,true⟩,⟨46,24,false⟩,⟨46,8,true⟩,⟨47,24,false⟩,⟨47,8,true⟩,⟨48,24,false⟩,⟨48,8,true⟩,⟨49,24,false⟩,⟨49,8,true⟩,⟨50,24,false⟩,⟨50,8,true⟩,⟨51,24,false⟩,⟨51,8,true⟩,⟨52,24,false⟩,⟨52,8,true⟩,⟨53,24,false⟩,⟨53,8,true⟩,⟨54,24,false⟩,⟨54,8,true⟩,⟨55,24,false⟩,⟨55,8,true⟩,⟨56,24,false⟩,⟨56,8,true⟩,⟨57,24,false⟩,⟨57,8,true⟩,⟨58,24,false⟩]
theorem ownedB3000 : Approved.{u} bookB3000 := (and_merge (and_merge paid036 paid037) (and_merge paid038 (and_merge paid039 paid040)))
theorem auditB3000 : Operator.test bookB3000.toArray .west West.slab
    (B3000.entries.filter (belongs West.slab)) linksB3000 = true := by native_decide
theorem paidB3000 : Covers.{u} West.slab B3000.entries :=
  use_all ownedB3000 auditB3000
#print axioms paidB3000
end L128.Bound23.Operator.Data
