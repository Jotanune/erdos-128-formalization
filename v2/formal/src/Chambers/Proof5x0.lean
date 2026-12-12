import Chambers.Receipts
import Chambers.Fifth
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c0 : Evidence := chamberData% "data/chambers/c0.bin"
def c1 : Evidence := chamberData% "data/chambers/c1.bin"
def c2 : Evidence := chamberData% "data/chambers/c2.bin"
def c3 : Evidence := chamberData% "data/chambers/c3.bin"
def c4 : Evidence := chamberData% "data/chambers/c4.bin"
def c5 : Evidence := chamberData% "data/chambers/c5.bin"
def c6 : Evidence := chamberData% "data/chambers/c6.bin"
def c7 : Evidence := chamberData% "data/chambers/c7.bin"
def c8 : Evidence := chamberData% "data/chambers/c8.bin"
def c9 : Evidence := chamberData% "data/chambers/c9.bin"
def c10 : Evidence := chamberData% "data/chambers/c10.bin"
def c11 : Evidence := chamberData% "data/chambers/c11.bin"
def c12 : Evidence := chamberData% "data/chambers/c12.bin"
def c13 : Evidence := chamberData% "data/chambers/c13.bin"
def c14 : Evidence := chamberData% "data/chambers/c14.bin"
def c15 : Evidence := chamberData% "data/chambers/c15.bin"
def chain0 : Array Evidence := #[c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15]
theorem basis_checked_0 : Certified 5 false bin5 0 16 :=
  batch_ok (cs:=chain0) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_0
