import Operator.Uses
import Bound23.Terms.F1400
import Bound23.Tail
import Operator.Data.C080
import Operator.Data.C081
import Operator.Data.C082
import Operator.Data.C083
import Operator.Data.C084
import Operator.Data.C085
import Operator.Data.C086
import Operator.Data.C087
import Operator.Data.C088
import Operator.Data.C089
import Operator.Data.C090
import Operator.Data.C091
import Operator.Data.C092
import Operator.Data.C093
import Operator.Data.C094
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookF1400 : List Quote := (((values080 ++ (values081 ++ values082)) ++ ((values083 ++ values084) ++ (values085 ++ values086))) ++ (((values087 ++ values088) ++ (values089 ++ values090)) ++ ((values091 ++ values092) ++ (values093 ++ values094))))
def linksF1400 : List Use := [⟨3,4,false⟩,⟨4,4,false⟩,⟨5,4,false⟩,⟨6,4,false⟩,⟨7,32,false⟩,⟨8,4,false⟩,⟨9,4,false⟩,⟨10,4,false⟩,⟨11,4,false⟩,⟨12,4,false⟩,⟨13,32,false⟩,⟨14,4,false⟩,⟨15,4,false⟩,⟨16,8,false⟩,⟨17,4,false⟩,⟨18,4,false⟩,⟨19,4,false⟩,⟨20,4,false⟩,⟨21,8,false⟩,⟨22,16,false⟩,⟨23,4,false⟩,⟨24,4,false⟩,⟨25,4,false⟩,⟨26,4,false⟩,⟨27,16,false⟩,⟨28,16,false⟩,⟨29,4,false⟩,⟨30,4,false⟩,⟨31,4,false⟩,⟨32,4,false⟩,⟨33,4,false⟩,⟨34,4,false⟩,⟨35,4,false⟩,⟨36,4,false⟩,⟨37,4,false⟩,⟨38,8,false⟩,⟨39,8,false⟩,⟨40,4,false⟩,⟨41,4,false⟩,⟨42,8,false⟩,⟨43,4,false⟩,⟨44,4,false⟩,⟨45,4,false⟩,⟨46,4,false⟩,⟨47,4,false⟩,⟨48,4,false⟩,⟨49,64,false⟩,⟨50,1024,false⟩,⟨51,4,false⟩,⟨52,4,false⟩,⟨53,4,false⟩,⟨54,4,false⟩,⟨55,4,false⟩,⟨56,4,false⟩,⟨57,4,false⟩,⟨58,4,false⟩,⟨59,4,false⟩,⟨60,4,false⟩,⟨61,4,false⟩,⟨62,4,false⟩,⟨63,4,false⟩,⟨64,4,false⟩,⟨65,4,false⟩,⟨66,4,false⟩,⟨67,4,false⟩,⟨68,4,false⟩,⟨69,4,false⟩,⟨70,4,false⟩,⟨71,4,false⟩,⟨72,8,false⟩,⟨73,4,false⟩,⟨74,4,false⟩,⟨75,8,false⟩,⟨76,4,false⟩,⟨77,4,false⟩,⟨78,4,false⟩,⟨79,4,false⟩,⟨80,4,false⟩,⟨81,4,false⟩,⟨82,4,false⟩,⟨83,4,false⟩,⟨84,4,false⟩,⟨85,4,false⟩,⟨86,4,false⟩,⟨87,4,false⟩,⟨88,8,false⟩,⟨89,4,false⟩,⟨90,4,false⟩,⟨91,4,false⟩,⟨92,4,false⟩,⟨93,4,false⟩,⟨94,8,false⟩,⟨95,8,false⟩,⟨96,4,false⟩,⟨97,4,false⟩,⟨98,4,false⟩,⟨99,4,false⟩,⟨100,4,false⟩,⟨101,4,false⟩,⟨102,4,false⟩]
theorem ownedF1400 : Approved.{u} bookF1400 := (and_merge (and_merge (and_merge paid080 (and_merge paid081 paid082)) (and_merge (and_merge paid083 paid084) (and_merge paid085 paid086))) (and_merge (and_merge (and_merge paid087 paid088) (and_merge paid089 paid090)) (and_merge (and_merge paid091 paid092) (and_merge paid093 paid094))))
theorem auditF1400 : Operator.test bookF1400.toArray .line Tail.slab
    (F1400.entries.filter (belongs Tail.slab)) linksF1400 = true := by native_decide
theorem paidF1400 : Covers.{u} Tail.slab F1400.entries :=
  use_all ownedF1400 auditF1400
#print axioms paidF1400
end L128.Bound23.Operator.Data
