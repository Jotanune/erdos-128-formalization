import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack010 : List Decomp := operatorData% "data/ramp/D010.bin"
def values010 : List Quote := operatorQuote% "data/ramp/Q010.bin"
theorem psd010 : pack010.all Decomp.test = true := by native_decide
theorem base010 : pack010.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection010 : confirms Price.Atlas.page pack010 values010 = true := by native_decide
theorem paid010 (bcl : Selection.Partitions.{u}) : Approved.{u} values010 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd010 base010 projection010
#print axioms paid010
end L128.Bound23.Ramp.Data
