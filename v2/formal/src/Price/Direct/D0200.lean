import Price.Reader
import Price.Bank
import Bound23.Terms.D0200
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD0200 : List Plan := plansData% "data/charge/D0200.bin"
theorem auditD0200 : pairs layout measurements .east UpperA.slab
    (D0200.entries.filter (useRule 1002)) plansD0200 = true := by native_decide
theorem paidD0200 : PaidAt.{u} UpperA.slab 1002 D0200.entries :=
  paidAt checked auditD0200
#print axioms paidD0200
end L128.Bound23.Price.Direct
