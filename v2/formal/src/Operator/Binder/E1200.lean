import Operator.Uses
import Bound23.Terms.E1200
import Bound23.UpperB
import Operator.Data.C049
import Operator.Data.C050
import Operator.Data.C051
import Operator.Data.C052
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookE1200 : List Quote := ((values049 ++ values050) ++ (values051 ++ values052))
def linksE1200 : List Use := [⟨0,4,false⟩,⟨1,4,false⟩,⟨2,4,false⟩,⟨3,4,false⟩,⟨4,4,false⟩,⟨5,4,false⟩,⟨6,4,false⟩,⟨7,4,false⟩,⟨8,4,false⟩,⟨9,4,false⟩]
theorem ownedE1200 : Approved.{u} bookE1200 := (and_merge (and_merge paid049 paid050) (and_merge paid051 paid052))
theorem auditE1200 : Operator.test bookE1200.toArray .line UpperB.slab
    (E1200.entries.filter (belongs UpperB.slab)) linksE1200 = true := by native_decide
theorem paidE1200 : Covers.{u} UpperB.slab E1200.entries :=
  use_all ownedE1200 auditE1200
#print axioms paidE1200
end L128.Bound23.Operator.Data
