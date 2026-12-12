import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart038 : List Cubic.Rule := cubicData% "data/cubic/D038.bin"
def amount038 : List Quote := operatorQuote% "data/cubic/Q038.bin"
theorem tensors038 : chart038.all Cubic.Rule.test = true := by native_decide
theorem payment038 : Cubic.confirms Price.Atlas.page chart038 amount038 = true := by native_decide
theorem paid038 (bcl : Selection.Partitions.{u}) : Granted.{u} amount038 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors038 payment038
#print axioms tensors038
#print axioms payment038
#print axioms paid038
end L128.Bound23.Cubic.Data
