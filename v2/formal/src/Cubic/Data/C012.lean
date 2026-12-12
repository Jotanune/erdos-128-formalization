import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart012 : List Cubic.Rule := cubicData% "data/cubic/D012.bin"
def amount012 : List Quote := operatorQuote% "data/cubic/Q012.bin"
theorem tensors012 : chart012.all Cubic.Rule.test = true := by native_decide
theorem payment012 : Cubic.confirms Price.Atlas.page chart012 amount012 = true := by native_decide
theorem paid012 (bcl : Selection.Partitions.{u}) : Granted.{u} amount012 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors012 payment012
#print axioms tensors012
#print axioms payment012
#print axioms paid012
end L128.Bound23.Cubic.Data
