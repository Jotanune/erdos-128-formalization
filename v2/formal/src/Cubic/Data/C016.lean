import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart016 : List Cubic.Rule := cubicData% "data/cubic/D016.bin"
def amount016 : List Quote := operatorQuote% "data/cubic/Q016.bin"
theorem tensors016 : chart016.all Cubic.Rule.test = true := by native_decide
theorem payment016 : Cubic.confirms Price.Atlas.page chart016 amount016 = true := by native_decide
theorem paid016 (bcl : Selection.Partitions.{u}) : Granted.{u} amount016 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors016 payment016
#print axioms tensors016
#print axioms payment016
#print axioms paid016
end L128.Bound23.Cubic.Data
