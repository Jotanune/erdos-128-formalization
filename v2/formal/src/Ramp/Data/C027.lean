import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack027 : List Decomp := operatorData% "data/ramp/D027.bin"
def values027 : List Quote := operatorQuote% "data/ramp/Q027.bin"
theorem psd027 : pack027.all Decomp.test = true := by native_decide
theorem base027 : pack027.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection027 : confirms Price.Atlas.page pack027 values027 = true := by native_decide
theorem paid027 (bcl : Selection.Partitions.{u}) : Approved.{u} values027 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd027 base027 projection027
#print axioms paid027
end L128.Bound23.Ramp.Data
