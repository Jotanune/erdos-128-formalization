import Price.Reader
import Price.Bank
import Bound23.Terms.F0300
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF0300 : List Plan := plansData% "data/charge/F0300.bin"
theorem auditF0300 : pairs layout measurements .line Tail.slab
    (F0300.entries.filter (useRule 1056)) plansF0300 = true := by native_decide
theorem paidF0300 : PaidAt.{u} Tail.slab 1056 F0300.entries :=
  paidAt checked auditF0300
#print axioms paidF0300
end L128.Bound23.Price.Direct
