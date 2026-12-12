import Chambers.Receipts
import Chambers.Fifth
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c64 : Evidence := chamberData% "data/chambers/c64.bin"
def c65 : Evidence := chamberData% "data/chambers/c65.bin"
def chain64 : Array Evidence := #[c64,c65]
theorem basis_checked_64 : Certified 5 false bin5 64 66 :=
  batch_ok (cs:=chain64) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_64
