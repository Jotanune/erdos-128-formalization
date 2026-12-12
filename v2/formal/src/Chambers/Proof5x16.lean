import Chambers.Receipts
import Chambers.Fifth
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c16 : Evidence := chamberData% "data/chambers/c16.bin"
def c17 : Evidence := chamberData% "data/chambers/c17.bin"
def c18 : Evidence := chamberData% "data/chambers/c18.bin"
def c19 : Evidence := chamberData% "data/chambers/c19.bin"
def c20 : Evidence := chamberData% "data/chambers/c20.bin"
def c21 : Evidence := chamberData% "data/chambers/c21.bin"
def c22 : Evidence := chamberData% "data/chambers/c22.bin"
def c23 : Evidence := chamberData% "data/chambers/c23.bin"
def c24 : Evidence := chamberData% "data/chambers/c24.bin"
def c25 : Evidence := chamberData% "data/chambers/c25.bin"
def c26 : Evidence := chamberData% "data/chambers/c26.bin"
def c27 : Evidence := chamberData% "data/chambers/c27.bin"
def c28 : Evidence := chamberData% "data/chambers/c28.bin"
def c29 : Evidence := chamberData% "data/chambers/c29.bin"
def c30 : Evidence := chamberData% "data/chambers/c30.bin"
def c31 : Evidence := chamberData% "data/chambers/c31.bin"
def chain16 : Array Evidence := #[c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31]
theorem basis_checked_16 : Certified 5 false bin5 16 32 :=
  batch_ok (cs:=chain16) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_16
