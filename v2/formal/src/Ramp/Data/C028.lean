import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack028 : List Decomp := operatorData% "data/ramp/D028.bin"
def values028 : List Quote := operatorQuote% "data/ramp/Q028.bin"
theorem psd028 : pack028.all Decomp.test = true := by native_decide
theorem base028 : pack028.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection028 : confirms Price.Atlas.page pack028 values028 = true := by native_decide
theorem paid028 (bcl : Selection.Partitions.{u}) : Approved.{u} values028 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd028 base028 projection028
#print axioms paid028
end L128.Bound23.Ramp.Data
