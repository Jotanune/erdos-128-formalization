import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack009 : List Decomp := operatorData% "data/ramp/D009.bin"
def values009 : List Quote := operatorQuote% "data/ramp/Q009.bin"
theorem psd009 : pack009.all Decomp.test = true := by native_decide
theorem base009 : pack009.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection009 : confirms Price.Atlas.page pack009 values009 = true := by native_decide
theorem paid009 (bcl : Selection.Partitions.{u}) : Approved.{u} values009 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd009 base009 projection009
#print axioms paid009
end L128.Bound23.Ramp.Data
