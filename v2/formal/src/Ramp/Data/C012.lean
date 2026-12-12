import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack012 : List Decomp := operatorData% "data/ramp/D012.bin"
def values012 : List Quote := operatorQuote% "data/ramp/Q012.bin"
theorem psd012 : pack012.all Decomp.test = true := by native_decide
theorem base012 : pack012.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection012 : confirms Price.Atlas.page pack012 values012 = true := by native_decide
theorem paid012 (bcl : Selection.Partitions.{u}) : Approved.{u} values012 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd012 base012 projection012
#print axioms paid012
end L128.Bound23.Ramp.Data
