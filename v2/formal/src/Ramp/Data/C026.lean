import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack026 : List Decomp := operatorData% "data/ramp/D026.bin"
def values026 : List Quote := operatorQuote% "data/ramp/Q026.bin"
theorem psd026 : pack026.all Decomp.test = true := by native_decide
theorem base026 : pack026.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection026 : confirms Price.Atlas.page pack026 values026 = true := by native_decide
theorem paid026 (bcl : Selection.Partitions.{u}) : Approved.{u} values026 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd026 base026 projection026
#print axioms paid026
end L128.Bound23.Ramp.Data
