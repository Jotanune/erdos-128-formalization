import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart024 : List Cubic.Rule := cubicData% "data/cubic/D024.bin"
def amount024 : List Quote := operatorQuote% "data/cubic/Q024.bin"
theorem tensors024 : chart024.all Cubic.Rule.test = true := by native_decide
theorem payment024 : Cubic.confirms Price.Atlas.page chart024 amount024 = true := by native_decide
theorem paid024 (bcl : Selection.Partitions.{u}) : Granted.{u} amount024 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors024 payment024
#print axioms tensors024
#print axioms payment024
#print axioms paid024
end L128.Bound23.Cubic.Data
