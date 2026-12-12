import Operator.Uses
import Bound23.Terms.F1500
import Bound23.Tail
import Operator.Data.C094
import Operator.Data.C095
import Operator.Data.C096
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookF1500 : List Quote := (values094 ++ (values095 ++ values096))
def linksF1500 : List Use := [⟨8,4,false⟩,⟨9,4,false⟩,⟨10,4,false⟩,⟨11,4,false⟩,⟨12,16,false⟩,⟨13,4,false⟩,⟨14,4,false⟩,⟨15,4,false⟩,⟨16,16,false⟩,⟨17,8,false⟩,⟨18,8,false⟩,⟨19,4,false⟩,⟨20,8,false⟩,⟨21,4,false⟩,⟨22,8,false⟩,⟨23,8,false⟩,⟨24,4,false⟩,⟨25,4,false⟩,⟨26,8,false⟩,⟨27,4,false⟩,⟨28,8,false⟩,⟨29,4,false⟩,⟨30,2048,false⟩,⟨31,4,false⟩,⟨32,8,false⟩,⟨33,4,false⟩,⟨34,4,false⟩,⟨35,4,false⟩,⟨36,8,false⟩,⟨37,4,false⟩,⟨38,4,false⟩,⟨39,4,false⟩,⟨40,4,false⟩,⟨41,4,false⟩,⟨42,4,false⟩,⟨43,4,false⟩,⟨44,4,false⟩,⟨45,4,false⟩,⟨46,4,false⟩,⟨47,4,false⟩,⟨48,4,false⟩,⟨49,8,false⟩,⟨50,4,false⟩,⟨51,4,false⟩,⟨52,4,false⟩,⟨53,4,false⟩,⟨54,4,false⟩,⟨55,8,false⟩,⟨56,4,false⟩,⟨57,4,false⟩,⟨58,4,false⟩,⟨59,4,false⟩,⟨60,4,false⟩,⟨61,4,false⟩]
theorem ownedF1500 : Approved.{u} bookF1500 := (and_merge paid094 (and_merge paid095 paid096))
theorem auditF1500 : Operator.test bookF1500.toArray .line Tail.slab
    (F1500.entries.filter (belongs Tail.slab)) linksF1500 = true := by native_decide
theorem paidF1500 : Covers.{u} Tail.slab F1500.entries :=
  use_all ownedF1500 auditF1500
#print axioms paidF1500
end L128.Bound23.Operator.Data
