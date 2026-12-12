import Price.Reader
import Price.Bank
import Bound23.Terms.E0500
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE0500 : List Plan := plansData% "data/charge/E0500.bin"
theorem auditE0500 : pairs layout measurements .line UpperB.slab
    (E0500.entries.filter (useRule 1002)) plansE0500 = true := by native_decide
theorem paidE0500 : PaidAt.{u} UpperB.slab 1002 E0500.entries :=
  paidAt checked auditE0500
#print axioms paidE0500
end L128.Bound23.Price.Direct
