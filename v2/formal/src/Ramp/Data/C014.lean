import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack014 : List Decomp := operatorData% "data/ramp/D014.bin"
def values014 : List Quote := operatorQuote% "data/ramp/Q014.bin"
theorem psd014 : pack014.all Decomp.test = true := by native_decide
theorem base014 : pack014.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection014 : confirms Price.Atlas.page pack014 values014 = true := by native_decide
theorem paid014 (bcl : Selection.Partitions.{u}) : Approved.{u} values014 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd014 base014 projection014
#print axioms paid014
end L128.Bound23.Ramp.Data
