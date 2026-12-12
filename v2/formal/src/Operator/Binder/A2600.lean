import Operator.Uses
import Bound23.Terms.A2600
import Bound23.Lower
import Operator.Data.C023
import Operator.Data.C024
import Operator.Data.C025
import Operator.Data.C026
import Operator.Data.C027
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookA2600 : List Quote := ((values023 ++ values024) ++ (values025 ++ (values026 ++ values027)))
def linksA2600 : List Use := [⟨8,4,false⟩,⟨8,4,true⟩,⟨9,4,false⟩,⟨9,4,true⟩,⟨10,8,false⟩,⟨10,8,true⟩,⟨11,16,false⟩,⟨11,16,true⟩,⟨12,64,false⟩,⟨12,64,true⟩,⟨13,16,false⟩,⟨13,16,true⟩,⟨14,4,false⟩,⟨14,4,true⟩,⟨15,4,false⟩,⟨15,4,true⟩,⟨16,4,false⟩,⟨16,4,true⟩,⟨17,4,false⟩,⟨17,4,true⟩,⟨18,2500,false⟩,⟨18,2500,true⟩,⟨19,4,false⟩,⟨19,4,true⟩,⟨20,64,false⟩,⟨20,64,true⟩,⟨21,4,false⟩,⟨21,4,true⟩,⟨22,4,false⟩,⟨22,4,true⟩,⟨23,4,false⟩,⟨23,4,true⟩,⟨24,4,false⟩,⟨24,4,true⟩,⟨25,8,false⟩,⟨25,8,true⟩,⟨26,8,false⟩,⟨26,8,true⟩,⟨27,8,false⟩,⟨27,8,true⟩,⟨28,8,false⟩,⟨28,8,true⟩,⟨29,8,false⟩,⟨29,8,true⟩,⟨30,4,false⟩,⟨30,4,true⟩,⟨31,4,false⟩,⟨31,4,true⟩,⟨32,4,false⟩,⟨32,4,true⟩,⟨33,8,false⟩,⟨33,8,true⟩,⟨34,8,false⟩,⟨34,8,true⟩,⟨35,8,false⟩,⟨35,8,true⟩,⟨36,4,false⟩,⟨36,4,true⟩,⟨37,8,false⟩,⟨37,4,true⟩,⟨38,4,false⟩,⟨38,8,true⟩,⟨39,4,false⟩,⟨39,4,true⟩,⟨40,4,false⟩,⟨40,4,true⟩,⟨41,4,false⟩,⟨41,4,true⟩,⟨42,4,false⟩,⟨42,4,true⟩,⟨43,4,false⟩,⟨43,4,true⟩,⟨44,4,false⟩,⟨44,4,true⟩,⟨45,4,false⟩,⟨45,4,true⟩,⟨46,4,false⟩,⟨46,4,true⟩,⟨47,4,false⟩,⟨47,4,true⟩,⟨48,4,false⟩,⟨48,4,true⟩,⟨49,4,false⟩,⟨49,8,true⟩,⟨50,4,false⟩,⟨50,4,true⟩,⟨51,4,false⟩,⟨51,4,true⟩,⟨52,4,false⟩,⟨52,4,true⟩,⟨53,4,false⟩,⟨53,4,true⟩,⟨54,4,false⟩,⟨54,4,true⟩,⟨55,4,false⟩,⟨55,4,true⟩,⟨56,4,false⟩,⟨56,4,true⟩,⟨57,4,false⟩,⟨57,4,true⟩]
theorem ownedA2600 : Approved.{u} bookA2600 := (and_merge (and_merge paid023 paid024) (and_merge paid025 (and_merge paid026 paid027)))
theorem auditA2600 : Operator.test bookA2600.toArray .quad Lower.slab
    (A2600.entries.filter (belongs Lower.slab)) linksA2600 = true := by native_decide
theorem paidA2600 : Covers.{u} Lower.slab A2600.entries :=
  use_all ownedA2600 auditA2600
#print axioms paidA2600
end L128.Bound23.Operator.Data
