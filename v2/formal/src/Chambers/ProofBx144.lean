import Chambers.Receipts
import Chambers.InputsB
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c210 : Evidence := chamberData% "data/chambers/c210.bin"
def c211 : Evidence := chamberData% "data/chambers/c211.bin"
def c212 : Evidence := chamberData% "data/chambers/c212.bin"
def c213 : Evidence := chamberData% "data/chambers/c213.bin"
def c214 : Evidence := chamberData% "data/chambers/c214.bin"
def c215 : Evidence := chamberData% "data/chambers/c215.bin"
def c216 : Evidence := chamberData% "data/chambers/c216.bin"
def c217 : Evidence := chamberData% "data/chambers/c217.bin"
def c218 : Evidence := chamberData% "data/chambers/c218.bin"
def c219 : Evidence := chamberData% "data/chambers/c219.bin"
def chain210 : Array Evidence := #[c210,c211,c212,c213,c214,c215,c216,c217,c218,c219]
theorem basis_checked_210 : Certified 4 true binB 144 154 :=
  batch_ok (cs:=chain210) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_210
