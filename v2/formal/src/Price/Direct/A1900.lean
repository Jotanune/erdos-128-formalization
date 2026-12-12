import Price.Reader
import Price.Bank
import Bound23.Terms.A1900
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA1900 : List Plan := plansData% "data/charge/A1900.bin"
theorem auditA1900 : pairs layout measurements .quad Lower.slab
    (A1900.entries.filter (useRule 1672)) plansA1900 = true := by native_decide
theorem paidA1900 : PaidAt.{u} Lower.slab 1672 A1900.entries :=
  paidAt checked auditA1900
#print axioms paidA1900
end L128.Bound23.Price.Direct
