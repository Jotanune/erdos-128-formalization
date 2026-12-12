import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack003 : List Decomp := operatorData% "data/ramp/D003.bin"
def values003 : List Quote := operatorQuote% "data/ramp/Q003.bin"
theorem psd003 : pack003.all Decomp.test = true := by native_decide
theorem base003 : pack003.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection003 : confirms Price.Atlas.page pack003 values003 = true := by native_decide
theorem paid003 (bcl : Selection.Partitions.{u}) : Approved.{u} values003 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd003 base003 projection003
#print axioms paid003
end L128.Bound23.Ramp.Data
