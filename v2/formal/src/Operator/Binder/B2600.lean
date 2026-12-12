import Operator.Uses
import Bound23.Terms.B2600
import Bound23.West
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
def bookB2600 : List Quote := ((values023 ++ values024) ++ (values025 ++ (values026 ++ values027)))
def linksB2600 : List Use := [⟨8,40,true⟩,⟨9,120,false⟩,⟨9,40,true⟩,⟨10,240,false⟩,⟨10,80,true⟩,⟨11,480,false⟩,⟨11,160,true⟩,⟨12,1920,false⟩,⟨12,640,true⟩,⟨13,480,false⟩,⟨13,160,true⟩,⟨14,120,false⟩,⟨14,40,true⟩,⟨15,120,false⟩,⟨15,40,true⟩,⟨16,120,false⟩,⟨16,40,true⟩,⟨17,120,false⟩,⟨17,40,true⟩,⟨18,15000,false⟩,⟨18,5000,true⟩,⟨19,120,false⟩,⟨19,40,true⟩,⟨20,1920,false⟩,⟨20,640,true⟩,⟨21,120,false⟩,⟨21,40,true⟩,⟨22,120,false⟩,⟨22,40,true⟩,⟨23,120,false⟩,⟨23,40,true⟩,⟨24,120,false⟩,⟨24,40,true⟩,⟨25,240,false⟩,⟨25,80,true⟩,⟨26,240,false⟩,⟨26,80,true⟩,⟨27,240,false⟩,⟨27,80,true⟩,⟨28,240,false⟩,⟨28,80,true⟩,⟨29,240,false⟩,⟨29,80,true⟩,⟨30,120,false⟩,⟨30,40,true⟩,⟨31,120,false⟩,⟨31,40,true⟩,⟨32,120,false⟩,⟨32,40,true⟩,⟨33,240,false⟩,⟨33,80,true⟩,⟨34,240,false⟩,⟨34,80,true⟩,⟨35,48,false⟩,⟨35,16,true⟩,⟨36,24,false⟩,⟨36,8,true⟩,⟨37,24,false⟩,⟨37,8,true⟩,⟨38,24,false⟩,⟨38,8,true⟩,⟨39,24,false⟩,⟨39,8,true⟩,⟨40,24,false⟩,⟨40,8,true⟩,⟨41,24,false⟩,⟨41,8,true⟩,⟨42,24,false⟩,⟨42,8,true⟩,⟨43,24,false⟩,⟨43,8,true⟩,⟨44,24,false⟩,⟨44,8,true⟩,⟨45,24,false⟩,⟨45,8,true⟩,⟨46,24,false⟩,⟨46,8,true⟩,⟨47,24,false⟩,⟨47,8,true⟩,⟨48,24,false⟩,⟨48,8,true⟩,⟨49,24,false⟩,⟨49,8,true⟩,⟨50,24,false⟩,⟨50,8,true⟩,⟨51,24,false⟩,⟨51,8,true⟩,⟨52,24,false⟩,⟨52,8,true⟩,⟨53,24,false⟩,⟨53,8,true⟩,⟨54,24,false⟩,⟨54,8,true⟩,⟨55,24,false⟩,⟨55,8,true⟩,⟨56,24,false⟩,⟨56,8,true⟩,⟨57,24,false⟩,⟨57,8,true⟩,⟨58,24,false⟩]
theorem ownedB2600 : Approved.{u} bookB2600 := (and_merge (and_merge paid023 paid024) (and_merge paid025 (and_merge paid026 paid027)))
theorem auditB2600 : Operator.test bookB2600.toArray .west West.slab
    (B2600.entries.filter (belongs West.slab)) linksB2600 = true := by native_decide
theorem paidB2600 : Covers.{u} West.slab B2600.entries :=
  use_all ownedB2600 auditB2600
#print axioms paidB2600
end L128.Bound23.Operator.Data
