import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack000 : List Decomp := operatorData% "data/ramp/D000.bin"
def values000 : List Quote := operatorQuote% "data/ramp/Q000.bin"
theorem psd000 : pack000.all Decomp.test = true := by native_decide
theorem base000 : pack000.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection000 : confirms Price.Atlas.page pack000 values000 = true := by native_decide
theorem paid000 (bcl : Selection.Partitions.{u}) : Approved.{u} values000 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd000 base000 projection000
#print axioms paid000
end L128.Bound23.Ramp.Data
