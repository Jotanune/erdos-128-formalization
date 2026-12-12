import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack021 : List Decomp := operatorData% "data/ramp/D021.bin"
def values021 : List Quote := operatorQuote% "data/ramp/Q021.bin"
theorem psd021 : pack021.all Decomp.test = true := by native_decide
theorem base021 : pack021.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection021 : confirms Price.Atlas.page pack021 values021 = true := by native_decide
theorem paid021 (bcl : Selection.Partitions.{u}) : Approved.{u} values021 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd021 base021 projection021
#print axioms paid021
end L128.Bound23.Ramp.Data
