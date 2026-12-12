import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart022 : List Cubic.Rule := cubicData% "data/cubic/D022.bin"
def amount022 : List Quote := operatorQuote% "data/cubic/Q022.bin"
theorem tensors022 : chart022.all Cubic.Rule.test = true := by native_decide
theorem payment022 : Cubic.confirms Price.Atlas.page chart022 amount022 = true := by native_decide
theorem paid022 (bcl : Selection.Partitions.{u}) : Granted.{u} amount022 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors022 payment022
#print axioms tensors022
#print axioms payment022
#print axioms paid022
end L128.Bound23.Cubic.Data
