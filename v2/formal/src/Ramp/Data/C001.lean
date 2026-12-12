import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack001 : List Decomp := operatorData% "data/ramp/D001.bin"
def values001 : List Quote := operatorQuote% "data/ramp/Q001.bin"
theorem psd001 : pack001.all Decomp.test = true := by native_decide
theorem base001 : pack001.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection001 : confirms Price.Atlas.page pack001 values001 = true := by native_decide
theorem paid001 (bcl : Selection.Partitions.{u}) : Approved.{u} values001 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd001 base001 projection001
#print axioms paid001
end L128.Bound23.Ramp.Data
