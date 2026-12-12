import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart021 : List Cubic.Rule := cubicData% "data/cubic/D021.bin"
def amount021 : List Quote := operatorQuote% "data/cubic/Q021.bin"
theorem tensors021 : chart021.all Cubic.Rule.test = true := by native_decide
theorem payment021 : Cubic.confirms Price.Atlas.page chart021 amount021 = true := by native_decide
theorem paid021 (bcl : Selection.Partitions.{u}) : Granted.{u} amount021 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors021 payment021
#print axioms tensors021
#print axioms payment021
#print axioms paid021
end L128.Bound23.Cubic.Data
