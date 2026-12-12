import Chambers.Receipts
import Chambers.InputsB
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c66 : Evidence := chamberData% "data/chambers/c66.bin"
def c67 : Evidence := chamberData% "data/chambers/c67.bin"
def c68 : Evidence := chamberData% "data/chambers/c68.bin"
def c69 : Evidence := chamberData% "data/chambers/c69.bin"
def c70 : Evidence := chamberData% "data/chambers/c70.bin"
def c71 : Evidence := chamberData% "data/chambers/c71.bin"
def c72 : Evidence := chamberData% "data/chambers/c72.bin"
def c73 : Evidence := chamberData% "data/chambers/c73.bin"
def c74 : Evidence := chamberData% "data/chambers/c74.bin"
def c75 : Evidence := chamberData% "data/chambers/c75.bin"
def c76 : Evidence := chamberData% "data/chambers/c76.bin"
def c77 : Evidence := chamberData% "data/chambers/c77.bin"
def c78 : Evidence := chamberData% "data/chambers/c78.bin"
def c79 : Evidence := chamberData% "data/chambers/c79.bin"
def c80 : Evidence := chamberData% "data/chambers/c80.bin"
def c81 : Evidence := chamberData% "data/chambers/c81.bin"
def chain66 : Array Evidence := #[c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81]
theorem basis_checked_66 : Certified 4 true binB 0 16 :=
  batch_ok (cs:=chain66) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_66
