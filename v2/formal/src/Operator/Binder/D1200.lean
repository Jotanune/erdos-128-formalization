import Operator.Uses
import Bound23.Terms.D1200
import Bound23.UpperA
import Operator.Data.C049
import Operator.Data.C050
import Operator.Data.C051
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookD1200 : List Quote := (values049 ++ (values050 ++ values051))
def linksD1200 : List Use := [⟨0,4,false⟩,⟨1,4,false⟩,⟨2,4,false⟩,⟨3,4,false⟩,⟨4,4,false⟩,⟨5,4,false⟩,⟨6,4,false⟩,⟨7,4,false⟩,⟨8,4,false⟩]
theorem ownedD1200 : Approved.{u} bookD1200 := (and_merge paid049 (and_merge paid050 paid051))
theorem auditD1200 : Operator.test bookD1200.toArray .east UpperA.slab
    (D1200.entries.filter (belongs UpperA.slab)) linksD1200 = true := by native_decide
theorem paidD1200 : Covers.{u} UpperA.slab D1200.entries :=
  use_all ownedD1200 auditD1200
#print axioms paidD1200
end L128.Bound23.Operator.Data
