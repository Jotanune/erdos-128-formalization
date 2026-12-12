import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack013 : List Decomp := operatorData% "data/ramp/D013.bin"
def values013 : List Quote := operatorQuote% "data/ramp/Q013.bin"
theorem psd013 : pack013.all Decomp.test = true := by native_decide
theorem base013 : pack013.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection013 : confirms Price.Atlas.page pack013 values013 = true := by native_decide
theorem paid013 (bcl : Selection.Partitions.{u}) : Approved.{u} values013 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd013 base013 projection013
#print axioms paid013
end L128.Bound23.Ramp.Data
