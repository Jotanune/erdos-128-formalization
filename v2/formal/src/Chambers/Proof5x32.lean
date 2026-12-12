import Chambers.Receipts
import Chambers.Fifth
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c32 : Evidence := chamberData% "data/chambers/c32.bin"
def c33 : Evidence := chamberData% "data/chambers/c33.bin"
def c34 : Evidence := chamberData% "data/chambers/c34.bin"
def c35 : Evidence := chamberData% "data/chambers/c35.bin"
def c36 : Evidence := chamberData% "data/chambers/c36.bin"
def c37 : Evidence := chamberData% "data/chambers/c37.bin"
def c38 : Evidence := chamberData% "data/chambers/c38.bin"
def c39 : Evidence := chamberData% "data/chambers/c39.bin"
def c40 : Evidence := chamberData% "data/chambers/c40.bin"
def c41 : Evidence := chamberData% "data/chambers/c41.bin"
def c42 : Evidence := chamberData% "data/chambers/c42.bin"
def c43 : Evidence := chamberData% "data/chambers/c43.bin"
def c44 : Evidence := chamberData% "data/chambers/c44.bin"
def c45 : Evidence := chamberData% "data/chambers/c45.bin"
def c46 : Evidence := chamberData% "data/chambers/c46.bin"
def c47 : Evidence := chamberData% "data/chambers/c47.bin"
def chain32 : Array Evidence := #[c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47]
theorem basis_checked_32 : Certified 5 false bin5 32 48 :=
  batch_ok (cs:=chain32) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_32
