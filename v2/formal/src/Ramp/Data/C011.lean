import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack011 : List Decomp := operatorData% "data/ramp/D011.bin"
def values011 : List Quote := operatorQuote% "data/ramp/Q011.bin"
theorem psd011 : pack011.all Decomp.test = true := by native_decide
theorem base011 : pack011.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection011 : confirms Price.Atlas.page pack011 values011 = true := by native_decide
theorem paid011 (bcl : Selection.Partitions.{u}) : Approved.{u} values011 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd011 base011 projection011
#print axioms paid011
end L128.Bound23.Ramp.Data
