import Price.Reader
import Price.Bank
import Bound23.Terms.D0500
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD0500 : List Plan := plansData% "data/charge/D0500.bin"
theorem auditD0500 : pairs layout measurements .east UpperA.slab
    (D0500.entries.filter (useRule 1002)) plansD0500 = true := by native_decide
theorem paidD0500 : PaidAt.{u} UpperA.slab 1002 D0500.entries :=
  paidAt checked auditD0500
#print axioms paidD0500
end L128.Bound23.Price.Direct
