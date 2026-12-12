import Price.Reader
import Price.Bank
import Bound23.Terms.F1100
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF1100 : List Plan := plansData% "data/charge/F1100.bin"
theorem auditF1100 : pairs layout measurements .line Tail.slab
    (F1100.entries.filter (useRule 1056)) plansF1100 = true := by native_decide
theorem paidF1100 : PaidAt.{u} Tail.slab 1056 F1100.entries :=
  paidAt checked auditF1100
#print axioms paidF1100
end L128.Bound23.Price.Direct
