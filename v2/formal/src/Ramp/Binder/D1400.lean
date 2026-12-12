import Ramp.Location
import Bound23.Terms.D1400
import Bound23.UpperA
import Ramp.Data.C000
import Ramp.Data.C001
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookD1400 : List Quote := (values000 ++ values001)
def linksD1400 : List Use := [⟨0,15720400226593750000000000,false⟩,⟨1,10501248472475000000000000,false⟩,⟨2,78542809493750000000000,false⟩,⟨3,264683111206054687500,false⟩,⟨4,7627385277525000000000000,false⟩,⟨5,47406556316400000000000000,false⟩,⟨6,55919689697750000000000000,false⟩,⟨7,4723477162387500000000000,false⟩,⟨8,40458827207625000000000000,false⟩,⟨9,4204755275175000000000000,false⟩,⟨10,9496652717286800000000000000,false⟩,⟨11,45054665025150000000000000,false⟩]
theorem ownedD1400 (bcl : Selection.Partitions.{u}) : Approved.{u} bookD1400 := (and_merge (paid000 bcl) (paid001 bcl))
theorem auditD1400 : Operator.test bookD1400.toArray .east UpperA.slab
    (D1400.entries.filter (Ramp.belongs UpperA.slab)) linksD1400 = true := by native_decide
theorem paidD1400 (bcl : Selection.Partitions.{u}) : Ramp.Covers.{u} UpperA.slab D1400.entries :=
  use_all (ownedD1400 bcl) auditD1400
#print axioms paidD1400
end L128.Bound23.Ramp.Data
