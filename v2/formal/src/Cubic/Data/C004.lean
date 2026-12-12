import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart004 : List Cubic.Rule := cubicData% "data/cubic/D004.bin"
def amount004 : List Quote := operatorQuote% "data/cubic/Q004.bin"
theorem tensors004 : chart004.all Cubic.Rule.test = true := by native_decide
theorem payment004 : Cubic.confirms Price.Atlas.page chart004 amount004 = true := by native_decide
theorem paid004 (bcl : Selection.Partitions.{u}) : Granted.{u} amount004 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors004 payment004
#print axioms tensors004
#print axioms payment004
#print axioms paid004
end L128.Bound23.Cubic.Data
