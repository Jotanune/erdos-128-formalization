import Price.Reader
import Price.Bank
import Bound23.Terms.D0800
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD0800 : List Plan := plansData% "data/charge/D0800.bin"
theorem auditD0800 : pairs layout measurements .east UpperA.slab
    (D0800.entries.filter (useRule 1002)) plansD0800 = true := by native_decide
theorem paidD0800 : PaidAt.{u} UpperA.slab 1002 D0800.entries :=
  paidAt checked auditD0800
#print axioms paidD0800
end L128.Bound23.Price.Direct
