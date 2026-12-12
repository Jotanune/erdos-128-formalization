import Operator.Uses
import Bound23.Terms.E1300
import Bound23.UpperB
import Operator.Data.C052
import Operator.Data.C053
import Operator.Data.C054
import Operator.Data.C055
import Operator.Data.C056
import Operator.Data.C057
import Operator.Data.C058
import Operator.Data.C059
import Operator.Data.C060
import Operator.Data.C061
import Operator.Data.C062
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookE1300 : List Quote := (((values052 ++ values053) ++ (values054 ++ (values055 ++ values056))) ++ ((values057 ++ (values058 ++ values059)) ++ (values060 ++ (values061 ++ values062))))
def linksE1300 : List Use := [⟨1,4,false⟩,⟨2,4,false⟩,⟨3,4,false⟩,⟨4,4,false⟩,⟨5,4,false⟩,⟨6,4,false⟩,⟨7,4,false⟩,⟨8,4,false⟩,⟨9,4,false⟩,⟨10,4,false⟩,⟨11,4,false⟩,⟨12,4,false⟩,⟨13,4,false⟩,⟨14,4,false⟩,⟨15,4,false⟩,⟨16,8,false⟩,⟨17,4,false⟩,⟨18,4,false⟩,⟨19,4,false⟩,⟨20,4,false⟩,⟨21,4,false⟩,⟨22,4,false⟩,⟨23,4,false⟩,⟨24,8,false⟩,⟨25,4,false⟩,⟨26,4,false⟩,⟨27,4,false⟩,⟨28,8,false⟩,⟨29,4,false⟩,⟨30,4,false⟩,⟨31,4,false⟩,⟨32,4,false⟩,⟨33,4,false⟩,⟨34,4,false⟩,⟨35,4,false⟩,⟨36,4,false⟩,⟨37,4,false⟩,⟨38,4,false⟩,⟨39,4,false⟩,⟨40,4,false⟩,⟨41,4,false⟩,⟨42,8,false⟩,⟨43,4,false⟩,⟨44,4,false⟩,⟨45,4,false⟩,⟨46,4,false⟩,⟨47,4,false⟩,⟨48,4,false⟩,⟨49,4,false⟩,⟨50,4,false⟩,⟨51,4,false⟩,⟨52,4,false⟩,⟨53,4,false⟩,⟨54,4,false⟩,⟨55,4,false⟩,⟨56,8,false⟩,⟨57,4,false⟩,⟨58,4,false⟩,⟨59,4,false⟩,⟨60,4,false⟩,⟨61,8,false⟩,⟨62,4,false⟩,⟨63,4,false⟩,⟨64,4,false⟩,⟨65,4,false⟩,⟨66,4,false⟩,⟨67,4,false⟩,⟨68,4,false⟩,⟨69,8,false⟩,⟨70,4,false⟩,⟨71,8,false⟩,⟨72,4,false⟩,⟨73,4,false⟩,⟨74,4,false⟩,⟨75,4,false⟩,⟨76,4,false⟩,⟨77,4,false⟩,⟨78,4,false⟩,⟨79,4,false⟩,⟨80,8,false⟩,⟨81,4,false⟩,⟨82,4,false⟩,⟨83,4,false⟩,⟨84,4,false⟩,⟨85,4,false⟩,⟨86,4,false⟩,⟨87,4,false⟩,⟨88,4,false⟩,⟨89,4,false⟩,⟨90,4,false⟩,⟨91,4,false⟩,⟨92,4,false⟩,⟨93,4,false⟩,⟨94,4,false⟩,⟨95,4,false⟩,⟨96,4,false⟩,⟨97,4,false⟩,⟨98,4,false⟩,⟨99,4,false⟩,⟨100,4,false⟩]
theorem ownedE1300 : Approved.{u} bookE1300 := (and_merge (and_merge (and_merge paid052 paid053) (and_merge paid054 (and_merge paid055 paid056))) (and_merge (and_merge paid057 (and_merge paid058 paid059)) (and_merge paid060 (and_merge paid061 paid062))))
theorem auditE1300 : Operator.test bookE1300.toArray .line UpperB.slab
    (E1300.entries.filter (belongs UpperB.slab)) linksE1300 = true := by native_decide
theorem paidE1300 : Covers.{u} UpperB.slab E1300.entries :=
  use_all ownedE1300 auditE1300
#print axioms paidE1300
end L128.Bound23.Operator.Data
