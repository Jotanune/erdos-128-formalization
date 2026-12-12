import Operator.Uses
import Bound23.Terms.D1400
import Bound23.UpperA
import Operator.Data.C062
import Operator.Data.C063
import Operator.Data.C064
import Operator.Data.C065
import Operator.Data.C066
import Operator.Data.C067
import Operator.Data.C068
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookD1400 : List Quote := ((values062 ++ (values063 ++ values064)) ++ ((values065 ++ values066) ++ (values067 ++ values068)))
def linksD1400 : List Use := [⟨14,4,false⟩,⟨15,988000000000,false⟩,⟨16,988000000000,false⟩,⟨17,494000,false⟩,⟨18,1976000,false⟩,⟨19,123500,false⟩,⟨20,123500,false⟩,⟨21,12350000,false⟩,⟨22,7904000,false⟩,⟨23,123500,false⟩,⟨24,494000,false⟩,⟨25,494000,false⟩,⟨26,1929687500,false⟩,⟨27,123500,false⟩,⟨28,123500,false⟩,⟨29,31616000,false⟩,⟨30,3952000,false⟩,⟨31,247000,false⟩,⟨32,3952000,false⟩,⟨33,7904000,false⟩,⟨34,63232000,false⟩,⟨35,123500,false⟩,⟨36,494000000000,false⟩,⟨37,494000000000,false⟩,⟨38,988000000000,false⟩,⟨39,988000000000,false⟩,⟨40,123500,false⟩,⟨41,494000,false⟩,⟨42,494000,false⟩,⟨43,1929687500,false⟩,⟨44,494000,false⟩,⟨45,31616000,false⟩,⟨46,494000,false⟩,⟨47,123500,false⟩,⟨48,494000,false⟩,⟨49,123500,false⟩,⟨50,123500,false⟩,⟨51,123500,false⟩,⟨52,4,false⟩,⟨53,4,false⟩,⟨54,4,false⟩,⟨55,8,false⟩,⟨56,4,false⟩,⟨57,4,false⟩,⟨58,4,false⟩,⟨59,4,false⟩,⟨60,4,false⟩,⟨61,4,false⟩,⟨62,4,false⟩,⟨63,4,false⟩,⟨64,4,false⟩,⟨65,4,false⟩,⟨66,4,false⟩,⟨67,4,false⟩,⟨68,4,false⟩,⟨69,4,false⟩,⟨70,4,false⟩,⟨71,4,false⟩,⟨72,4,false⟩,⟨73,4,false⟩,⟨74,4,false⟩,⟨75,4,false⟩,⟨76,8,false⟩,⟨77,4,false⟩,⟨78,8,false⟩,⟨79,8,false⟩,⟨80,4,false⟩,⟨81,4,false⟩,⟨82,4,false⟩,⟨83,4,false⟩,⟨84,4,false⟩,⟨85,4,false⟩,⟨86,4,false⟩,⟨87,4,false⟩,⟨88,4,false⟩,⟨89,4,false⟩]
theorem ownedD1400 : Approved.{u} bookD1400 := (and_merge (and_merge paid062 (and_merge paid063 paid064)) (and_merge (and_merge paid065 paid066) (and_merge paid067 paid068)))
theorem auditD1400 : Operator.test bookD1400.toArray .east UpperA.slab
    (D1400.entries.filter (belongs UpperA.slab)) linksD1400 = true := by native_decide
theorem paidD1400 : Covers.{u} UpperA.slab D1400.entries :=
  use_all ownedD1400 auditD1400
#print axioms paidD1400
end L128.Bound23.Operator.Data
