import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack015 : List Decomp := operatorData% "data/ramp/D015.bin"
def values015 : List Quote := operatorQuote% "data/ramp/Q015.bin"
theorem psd015 : pack015.all Decomp.test = true := by native_decide
theorem base015 : pack015.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection015 : confirms Price.Atlas.page pack015 values015 = true := by native_decide
theorem paid015 (bcl : Selection.Partitions.{u}) : Approved.{u} values015 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd015 base015 projection015
#print axioms paid015
end L128.Bound23.Ramp.Data
