import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack025 : List Decomp := operatorData% "data/ramp/D025.bin"
def values025 : List Quote := operatorQuote% "data/ramp/Q025.bin"
theorem psd025 : pack025.all Decomp.test = true := by native_decide
theorem base025 : pack025.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection025 : confirms Price.Atlas.page pack025 values025 = true := by native_decide
theorem paid025 (bcl : Selection.Partitions.{u}) : Approved.{u} values025 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd025 base025 projection025
#print axioms paid025
end L128.Bound23.Ramp.Data
