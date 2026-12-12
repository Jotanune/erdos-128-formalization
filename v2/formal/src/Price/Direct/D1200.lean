import Price.Reader
import Price.Bank
import Bound23.Terms.D1200
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD1200 : List Plan := plansData% "data/charge/D1200.bin"
theorem auditD1200 : pairs layout measurements .east UpperA.slab
    (D1200.entries.filter (useRule 1002)) plansD1200 = true := by native_decide
theorem paidD1200 : PaidAt.{u} UpperA.slab 1002 D1200.entries :=
  paidAt checked auditD1200
#print axioms paidD1200
end L128.Bound23.Price.Direct
