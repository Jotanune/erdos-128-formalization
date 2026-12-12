import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack006 : List Decomp := operatorData% "data/ramp/D006.bin"
def values006 : List Quote := operatorQuote% "data/ramp/Q006.bin"
theorem psd006 : pack006.all Decomp.test = true := by native_decide
theorem base006 : pack006.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection006 : confirms Price.Atlas.page pack006 values006 = true := by native_decide
theorem paid006 (bcl : Selection.Partitions.{u}) : Approved.{u} values006 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd006 base006 projection006
#print axioms paid006
end L128.Bound23.Ramp.Data
