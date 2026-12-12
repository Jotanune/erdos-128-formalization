import Operator.Uses
import Bound23.Terms.E1400
import Bound23.UpperB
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
def bookE1400 : List Quote := ((values062 ++ (values063 ++ values064)) ++ ((values065 ++ values066) ++ (values067 ++ values068)))
def linksE1400 : List Use := [⟨15,4000000000,false⟩,⟨16,4000000000,false⟩,⟨17,400,false⟩,⟨18,1600,false⟩,⟨19,100,false⟩,⟨20,100,false⟩,⟨21,10000,false⟩,⟨22,6400,false⟩,⟨23,100,false⟩,⟨24,400,false⟩,⟨25,400,false⟩,⟨26,7812500,false⟩,⟨27,100,false⟩,⟨28,100,false⟩,⟨29,25600,false⟩,⟨30,3200,false⟩,⟨31,200,false⟩,⟨32,3200,false⟩,⟨33,6400,false⟩,⟨34,51200,false⟩,⟨35,100,false⟩,⟨36,2000000000,false⟩,⟨37,2000000000,false⟩,⟨38,4000000000,false⟩,⟨39,4000000000,false⟩,⟨40,100,false⟩,⟨41,400,false⟩,⟨42,400,false⟩,⟨43,7812500,false⟩,⟨44,400,false⟩,⟨45,25600,false⟩,⟨46,400,false⟩,⟨47,100,false⟩,⟨48,400,false⟩,⟨49,100,false⟩,⟨50,100,false⟩,⟨51,100,false⟩,⟨52,4,false⟩,⟨53,4,false⟩,⟨54,4,false⟩,⟨55,8,false⟩,⟨56,4,false⟩,⟨57,4,false⟩,⟨58,4,false⟩,⟨59,4,false⟩,⟨60,4,false⟩,⟨61,4,false⟩,⟨62,4,false⟩,⟨63,4,false⟩,⟨64,4,false⟩,⟨65,4,false⟩,⟨66,4,false⟩,⟨67,4,false⟩,⟨68,4,false⟩,⟨69,4,false⟩,⟨70,4,false⟩,⟨71,4,false⟩,⟨72,4,false⟩,⟨73,4,false⟩,⟨74,4,false⟩,⟨75,4,false⟩,⟨76,8,false⟩,⟨77,4,false⟩,⟨78,8,false⟩,⟨79,8,false⟩,⟨80,4,false⟩,⟨81,4,false⟩,⟨82,4,false⟩,⟨83,4,false⟩,⟨84,4,false⟩,⟨85,4,false⟩,⟨86,4,false⟩,⟨87,4,false⟩,⟨88,4,false⟩,⟨89,4,false⟩]
theorem ownedE1400 : Approved.{u} bookE1400 := (and_merge (and_merge paid062 (and_merge paid063 paid064)) (and_merge (and_merge paid065 paid066) (and_merge paid067 paid068)))
theorem auditE1400 : Operator.test bookE1400.toArray .line UpperB.slab
    (E1400.entries.filter (belongs UpperB.slab)) linksE1400 = true := by native_decide
theorem paidE1400 : Covers.{u} UpperB.slab E1400.entries :=
  use_all ownedE1400 auditE1400
#print axioms paidE1400
end L128.Bound23.Operator.Data
