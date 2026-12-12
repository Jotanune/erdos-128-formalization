import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart015 : List Cubic.Rule := cubicData% "data/cubic/D015.bin"
def amount015 : List Quote := operatorQuote% "data/cubic/Q015.bin"
theorem tensors015 : chart015.all Cubic.Rule.test = true := by native_decide
theorem payment015 : Cubic.confirms Price.Atlas.page chart015 amount015 = true := by native_decide
theorem paid015 (bcl : Selection.Partitions.{u}) : Granted.{u} amount015 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors015 payment015
#print axioms tensors015
#print axioms payment015
#print axioms paid015
end L128.Bound23.Cubic.Data
