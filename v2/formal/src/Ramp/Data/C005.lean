import Ramp.Projection
import Price.Plates
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def pack005 : List Decomp := operatorData% "data/ramp/D005.bin"
def values005 : List Quote := operatorQuote% "data/ramp/Q005.bin"
theorem psd005 : pack005.all Decomp.test = true := by native_decide
theorem base005 : pack005.all (fun d => Ramp.test d.stencil) = true := by decide +kernel
theorem projection005 : confirms Price.Atlas.page pack005 values005 = true := by native_decide
theorem paid005 (bcl : Selection.Partitions.{u}) : Approved.{u} values005 :=
  Ramp.obtain_all bcl Price.Atlas.complete psd005 base005 projection005
#print axioms paid005
end L128.Bound23.Ramp.Data
