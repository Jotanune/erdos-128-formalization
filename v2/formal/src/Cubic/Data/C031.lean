import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart031 : List Cubic.Rule := cubicData% "data/cubic/D031.bin"
def amount031 : List Quote := operatorQuote% "data/cubic/Q031.bin"
theorem tensors031 : chart031.all Cubic.Rule.test = true := by native_decide
theorem payment031 : Cubic.confirms Price.Atlas.page chart031 amount031 = true := by native_decide
theorem paid031 (bcl : Selection.Partitions.{u}) : Granted.{u} amount031 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors031 payment031
#print axioms tensors031
#print axioms payment031
#print axioms paid031
end L128.Bound23.Cubic.Data
