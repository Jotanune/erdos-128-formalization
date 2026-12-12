import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack017 : List Decomp := operatorData% "data/ramp/D017.bin"
def values017 : List Quote := operatorQuote% "data/ramp/Q017.bin"
theorem psd017 : pack017.all Decomp.test = true := by native_decide
theorem base017 : pack017.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection017 : confirms Price.Atlas.page pack017 values017 = true := by native_decide
theorem paid017 (bcl : Selection.Partitions.{u}) : Approved.{u} values017 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd017 base017 projection017
#print axioms paid017
end L128.Bound23.Ramp.Data
