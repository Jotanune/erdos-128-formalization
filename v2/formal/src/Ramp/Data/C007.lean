import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack007 : List Decomp := operatorData% "data/ramp/D007.bin"
def values007 : List Quote := operatorQuote% "data/ramp/Q007.bin"
theorem psd007 : pack007.all Decomp.test = true := by native_decide
theorem base007 : pack007.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection007 : confirms Price.Atlas.page pack007 values007 = true := by native_decide
theorem paid007 (bcl : Selection.Partitions.{u}) : Approved.{u} values007 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd007 base007 projection007
#print axioms paid007
end L128.Bound23.Ramp.Data
