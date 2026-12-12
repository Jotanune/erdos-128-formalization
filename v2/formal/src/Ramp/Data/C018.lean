import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack018 : List Decomp := operatorData% "data/ramp/D018.bin"
def values018 : List Quote := operatorQuote% "data/ramp/Q018.bin"
theorem psd018 : pack018.all Decomp.test = true := by native_decide
theorem base018 : pack018.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection018 : confirms Price.Atlas.page pack018 values018 = true := by native_decide
theorem paid018 (bcl : Selection.Partitions.{u}) : Approved.{u} values018 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd018 base018 projection018
#print axioms paid018
end L128.Bound23.Ramp.Data
