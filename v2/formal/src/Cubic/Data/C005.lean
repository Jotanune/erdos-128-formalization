import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart005 : List Cubic.Rule := cubicData% "data/cubic/D005.bin"
def amount005 : List Quote := operatorQuote% "data/cubic/Q005.bin"
theorem tensors005 : chart005.all Cubic.Rule.test = true := by native_decide
theorem payment005 : Cubic.confirms Price.Atlas.page chart005 amount005 = true := by native_decide
theorem paid005 (bcl : Selection.Partitions.{u}) : Granted.{u} amount005 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors005 payment005
#print axioms tensors005
#print axioms payment005
#print axioms paid005
end L128.Bound23.Cubic.Data
