import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack020 : List Decomp := operatorData% "data/ramp/D020.bin"
def values020 : List Quote := operatorQuote% "data/ramp/Q020.bin"
theorem psd020 : pack020.all Decomp.test = true := by native_decide
theorem base020 : pack020.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection020 : confirms Price.Atlas.page pack020 values020 = true := by native_decide
theorem paid020 (bcl : Selection.Partitions.{u}) : Approved.{u} values020 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd020 base020 projection020
#print axioms paid020
end L128.Bound23.Ramp.Data
