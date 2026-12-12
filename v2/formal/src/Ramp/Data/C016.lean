import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack016 : List Decomp := operatorData% "data/ramp/D016.bin"
def values016 : List Quote := operatorQuote% "data/ramp/Q016.bin"
theorem psd016 : pack016.all Decomp.test = true := by native_decide
theorem base016 : pack016.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection016 : confirms Price.Atlas.page pack016 values016 = true := by native_decide
theorem paid016 (bcl : Selection.Partitions.{u}) : Approved.{u} values016 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd016 base016 projection016
#print axioms paid016
end L128.Bound23.Ramp.Data
