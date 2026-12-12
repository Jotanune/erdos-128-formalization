import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart030 : List Cubic.Rule := cubicData% "data/cubic/D030.bin"
def amount030 : List Quote := operatorQuote% "data/cubic/Q030.bin"
theorem tensors030 : chart030.all Cubic.Rule.test = true := by native_decide
theorem payment030 : Cubic.confirms Price.Atlas.page chart030 amount030 = true := by native_decide
theorem paid030 (bcl : Selection.Partitions.{u}) : Granted.{u} amount030 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors030 payment030
#print axioms tensors030
#print axioms payment030
#print axioms paid030
end L128.Bound23.Cubic.Data
