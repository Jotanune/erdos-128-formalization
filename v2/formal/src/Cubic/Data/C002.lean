import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart002 : List Cubic.Rule := cubicData% "data/cubic/D002.bin"
def amount002 : List Quote := operatorQuote% "data/cubic/Q002.bin"
theorem tensors002 : chart002.all Cubic.Rule.test = true := by native_decide
theorem payment002 : Cubic.confirms Price.Atlas.page chart002 amount002 = true := by native_decide
theorem paid002 (bcl : Selection.Partitions.{u}) : Granted.{u} amount002 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors002 payment002
#print axioms tensors002
#print axioms payment002
#print axioms paid002
end L128.Bound23.Cubic.Data
