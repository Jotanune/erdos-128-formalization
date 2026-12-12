import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart026 : List Cubic.Rule := cubicData% "data/cubic/D026.bin"
def amount026 : List Quote := operatorQuote% "data/cubic/Q026.bin"
theorem tensors026 : chart026.all Cubic.Rule.test = true := by native_decide
theorem payment026 : Cubic.confirms Price.Atlas.page chart026 amount026 = true := by native_decide
theorem paid026 (bcl : Selection.Partitions.{u}) : Granted.{u} amount026 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors026 payment026
#print axioms tensors026
#print axioms payment026
#print axioms paid026
end L128.Bound23.Cubic.Data
