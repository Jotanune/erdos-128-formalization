import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack004 : List Decomp := operatorData% "data/ramp/D004.bin"
def values004 : List Quote := operatorQuote% "data/ramp/Q004.bin"
theorem psd004 : pack004.all Decomp.test = true := by native_decide
theorem base004 : pack004.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection004 : confirms Price.Atlas.page pack004 values004 = true := by native_decide
theorem paid004 (bcl : Selection.Partitions.{u}) : Approved.{u} values004 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd004 base004 projection004
#print axioms paid004
end L128.Bound23.Ramp.Data
