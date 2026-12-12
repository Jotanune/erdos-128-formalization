import Ramp.Location
import Bound23.Terms.E1400
import Bound23.UpperB
import Ramp.Data.C000
import Ramp.Data.C001
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookE1400 : List Quote := (values000 ++ values001)
def linksE1400 : List Use := [⟨0,3144080045318750000000000,false⟩,⟨1,10501248472475000000000000,false⟩,⟨2,78542809493750000000000,false⟩,⟨3,52936622241210937500,false⟩,⟨4,7627385277525000000000000,false⟩,⟨5,47406556316400000000000000,false⟩,⟨6,11183937939550000000000000,false⟩,⟨7,4723477162387500000000000,false⟩,⟨8,8091765441525000000000000,false⟩,⟨9,4204755275175000000000000,false⟩,⟨10,730511747483600000000000000,false⟩,⟨11,45054665025150000000000000,false⟩]
theorem ownedE1400 (bcl : Selection.Partitions.{u}) : Approved.{u} bookE1400 := (and_merge (paid000 bcl) (paid001 bcl))
theorem auditE1400 : Operator.test bookE1400.toArray .line UpperB.slab
    (E1400.entries.filter (Ramp.belongs UpperB.slab)) linksE1400 = true := by native_decide
theorem paidE1400 (bcl : Selection.Partitions.{u}) : Ramp.Covers.{u} UpperB.slab E1400.entries :=
  use_all (ownedE1400 bcl) auditE1400
#print axioms paidE1400
end L128.Bound23.Ramp.Data
