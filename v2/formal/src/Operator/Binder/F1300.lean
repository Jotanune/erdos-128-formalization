import Operator.Uses
import Bound23.Terms.F1300
import Bound23.Tail
import Operator.Data.C069
import Operator.Data.C070
import Operator.Data.C071
import Operator.Data.C072
import Operator.Data.C073
import Operator.Data.C074
import Operator.Data.C075
import Operator.Data.C076
import Operator.Data.C077
import Operator.Data.C078
import Operator.Data.C079
import Operator.Data.C080
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookF1300 : List Quote := (((values069 ++ (values070 ++ values071)) ++ (values072 ++ (values073 ++ values074))) ++ ((values075 ++ (values076 ++ values077)) ++ (values078 ++ (values079 ++ values080))))
def linksF1300 : List Use := [⟨0,4,false⟩,⟨1,4,false⟩,⟨2,32,false⟩,⟨3,4,false⟩,⟨4,4,false⟩,⟨5,4,false⟩,⟨6,4,false⟩,⟨7,4,false⟩,⟨8,4,false⟩,⟨9,4,false⟩,⟨10,4,false⟩,⟨11,4,false⟩,⟨12,4,false⟩,⟨13,4,false⟩,⟨14,4,false⟩,⟨15,16,false⟩,⟨16,4,false⟩,⟨17,4,false⟩,⟨18,4,false⟩,⟨19,4,false⟩,⟨20,4,false⟩,⟨21,8,false⟩,⟨22,4,false⟩,⟨23,4,false⟩,⟨24,4,false⟩,⟨25,4,false⟩,⟨26,16,false⟩,⟨27,4,false⟩,⟨28,4,false⟩,⟨29,4,false⟩,⟨30,4,false⟩,⟨31,4,false⟩,⟨32,4,false⟩,⟨33,4,false⟩,⟨34,4,false⟩,⟨35,4,false⟩,⟨36,4,false⟩,⟨37,16,false⟩,⟨38,4,false⟩,⟨39,4,false⟩,⟨40,32,false⟩,⟨41,4,false⟩,⟨42,8,false⟩,⟨43,4,false⟩,⟨44,4,false⟩,⟨45,4,false⟩,⟨46,8,false⟩,⟨47,4,false⟩,⟨48,4,false⟩,⟨49,4,false⟩,⟨50,4,false⟩,⟨51,4,false⟩,⟨52,4,false⟩,⟨53,4,false⟩,⟨54,4,false⟩,⟨55,4,false⟩]
theorem ownedF1300 : Approved.{u} bookF1300 := (and_merge (and_merge (and_merge paid069 (and_merge paid070 paid071)) (and_merge paid072 (and_merge paid073 paid074))) (and_merge (and_merge paid075 (and_merge paid076 paid077)) (and_merge paid078 (and_merge paid079 paid080))))
theorem auditF1300 : Operator.test bookF1300.toArray .line Tail.slab
    (F1300.entries.filter (belongs Tail.slab)) linksF1300 = true := by native_decide
theorem paidF1300 : Covers.{u} Tail.slab F1300.entries :=
  use_all ownedF1300 auditF1300
#print axioms paidF1300
end L128.Bound23.Operator.Data
