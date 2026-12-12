import Price.Reader
import Price.Bank
import Bound23.Terms.F0200
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF0200 : List Plan := plansData% "data/charge/F0200.bin"
theorem auditF0200 : pairs layout measurements .line Tail.slab
    (F0200.entries.filter (useRule 1056)) plansF0200 = true := by native_decide
theorem paidF0200 : PaidAt.{u} Tail.slab 1056 F0200.entries :=
  paidAt checked auditF0200
#print axioms paidF0200
end L128.Bound23.Price.Direct
