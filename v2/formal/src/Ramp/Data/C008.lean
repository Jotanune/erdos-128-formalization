import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack008 : List Decomp := operatorData% "data/ramp/D008.bin"
def values008 : List Quote := operatorQuote% "data/ramp/Q008.bin"
theorem psd008 : pack008.all Decomp.test = true := by native_decide
theorem base008 : pack008.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection008 : confirms Price.Atlas.page pack008 values008 = true := by native_decide
theorem paid008 (bcl : Selection.Partitions.{u}) : Approved.{u} values008 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd008 base008 projection008
#print axioms paid008
end L128.Bound23.Ramp.Data
