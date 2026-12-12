import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart028 : List Cubic.Rule := cubicData% "data/cubic/D028.bin"
def amount028 : List Quote := operatorQuote% "data/cubic/Q028.bin"
theorem tensors028 : chart028.all Cubic.Rule.test = true := by native_decide
theorem payment028 : Cubic.confirms Price.Atlas.page chart028 amount028 = true := by native_decide
theorem paid028 (bcl : Selection.Partitions.{u}) : Granted.{u} amount028 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors028 payment028
#print axioms tensors028
#print axioms payment028
#print axioms paid028
end L128.Bound23.Cubic.Data
