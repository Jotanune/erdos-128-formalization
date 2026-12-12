import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack022 : List Decomp := operatorData% "data/ramp/D022.bin"
def values022 : List Quote := operatorQuote% "data/ramp/Q022.bin"
theorem psd022 : pack022.all Decomp.test = true := by native_decide
theorem base022 : pack022.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection022 : confirms Price.Atlas.page pack022 values022 = true := by native_decide
theorem paid022 (bcl : Selection.Partitions.{u}) : Approved.{u} values022 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd022 base022 projection022
#print axioms paid022
end L128.Bound23.Ramp.Data
