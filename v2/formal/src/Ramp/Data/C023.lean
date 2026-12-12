import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack023 : List Decomp := operatorData% "data/ramp/D023.bin"
def values023 : List Quote := operatorQuote% "data/ramp/Q023.bin"
theorem psd023 : pack023.all Decomp.test = true := by native_decide
theorem base023 : pack023.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection023 : confirms Price.Atlas.page pack023 values023 = true := by native_decide
theorem paid023 (bcl : Selection.Partitions.{u}) : Approved.{u} values023 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd023 base023 projection023
#print axioms paid023
end L128.Bound23.Ramp.Data
