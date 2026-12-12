import Chambers.Receipts
import Chambers.InputsC
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c220 : Evidence := chamberData% "data/chambers/c220.bin"
def c221 : Evidence := chamberData% "data/chambers/c221.bin"
def c222 : Evidence := chamberData% "data/chambers/c222.bin"
def c223 : Evidence := chamberData% "data/chambers/c223.bin"
def c224 : Evidence := chamberData% "data/chambers/c224.bin"
def c225 : Evidence := chamberData% "data/chambers/c225.bin"
def chain220 : Array Evidence := #[c220,c221,c222,c223,c224,c225]
theorem basis_checked_220 : Certified 4 false binC 0 6 :=
  batch_ok (cs:=chain220) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_220
