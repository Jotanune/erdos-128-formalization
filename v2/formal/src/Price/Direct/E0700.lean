import Price.Reader
import Price.Bank
import Bound23.Terms.E0700
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE0700 : List Plan := plansData% "data/charge/E0700.bin"
theorem auditE0700 : pairs layout measurements .line UpperB.slab
    (E0700.entries.filter (useRule 1002)) plansE0700 = true := by native_decide
theorem paidE0700 : PaidAt.{u} UpperB.slab 1002 E0700.entries :=
  paidAt checked auditE0700
#print axioms paidE0700
end L128.Bound23.Price.Direct
