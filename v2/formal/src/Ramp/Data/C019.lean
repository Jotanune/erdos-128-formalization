import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack019 : List Decomp := operatorData% "data/ramp/D019.bin"
def values019 : List Quote := operatorQuote% "data/ramp/Q019.bin"
theorem psd019 : pack019.all Decomp.test = true := by native_decide
theorem base019 : pack019.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection019 : confirms Price.Atlas.page pack019 values019 = true := by native_decide
theorem paid019 (bcl : Selection.Partitions.{u}) : Approved.{u} values019 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd019 base019 projection019
#print axioms paid019
end L128.Bound23.Ramp.Data
