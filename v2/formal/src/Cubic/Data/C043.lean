import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart043 : List Cubic.Rule := cubicData% "data/cubic/D043.bin"
def amount043 : List Quote := operatorQuote% "data/cubic/Q043.bin"
theorem tensors043 : chart043.all Cubic.Rule.test = true := by native_decide
theorem payment043 : Cubic.confirms Price.Atlas.page chart043 amount043 = true := by native_decide
theorem paid043 (bcl : Selection.Partitions.{u}) : Granted.{u} amount043 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors043 payment043
#print axioms tensors043
#print axioms payment043
#print axioms paid043
end L128.Bound23.Cubic.Data
