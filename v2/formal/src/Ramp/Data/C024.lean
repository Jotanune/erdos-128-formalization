import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack024 : List Decomp := operatorData% "data/ramp/D024.bin"
def values024 : List Quote := operatorQuote% "data/ramp/Q024.bin"
theorem psd024 : pack024.all Decomp.test = true := by native_decide
theorem base024 : pack024.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection024 : confirms Price.Atlas.page pack024 values024 = true := by native_decide
theorem paid024 (bcl : Selection.Partitions.{u}) : Approved.{u} values024 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd024 base024 projection024
#print axioms paid024
end L128.Bound23.Ramp.Data
