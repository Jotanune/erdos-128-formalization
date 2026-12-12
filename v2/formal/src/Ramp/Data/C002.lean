import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack002 : List Decomp := operatorData% "data/ramp/D002.bin"
def values002 : List Quote := operatorQuote% "data/ramp/Q002.bin"
theorem psd002 : pack002.all Decomp.test = true := by native_decide
theorem base002 : pack002.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection002 : confirms Price.Atlas.page pack002 values002 = true := by native_decide
theorem paid002 (bcl : Selection.Partitions.{u}) : Approved.{u} values002 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd002 base002 projection002
#print axioms paid002
end L128.Bound23.Ramp.Data
