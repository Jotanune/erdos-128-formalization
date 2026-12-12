import Price.Reader
import Price.Bank
import Bound23.Terms.F0800
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF0800 : List Plan := plansData% "data/charge/F0800.bin"
theorem auditF0800 : pairs layout measurements .line Tail.slab
    (F0800.entries.filter (useRule 1056)) plansF0800 = true := by native_decide
theorem paidF0800 : PaidAt.{u} Tail.slab 1056 F0800.entries :=
  paidAt checked auditF0800
#print axioms paidF0800
end L128.Bound23.Price.Direct
