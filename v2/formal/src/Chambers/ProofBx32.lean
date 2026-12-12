import Chambers.Receipts
import Chambers.InputsB
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c98 : Evidence := chamberData% "data/chambers/c98.bin"
def c99 : Evidence := chamberData% "data/chambers/c99.bin"
def c100 : Evidence := chamberData% "data/chambers/c100.bin"
def c101 : Evidence := chamberData% "data/chambers/c101.bin"
def c102 : Evidence := chamberData% "data/chambers/c102.bin"
def c103 : Evidence := chamberData% "data/chambers/c103.bin"
def c104 : Evidence := chamberData% "data/chambers/c104.bin"
def c105 : Evidence := chamberData% "data/chambers/c105.bin"
def c106 : Evidence := chamberData% "data/chambers/c106.bin"
def c107 : Evidence := chamberData% "data/chambers/c107.bin"
def c108 : Evidence := chamberData% "data/chambers/c108.bin"
def c109 : Evidence := chamberData% "data/chambers/c109.bin"
def c110 : Evidence := chamberData% "data/chambers/c110.bin"
def c111 : Evidence := chamberData% "data/chambers/c111.bin"
def c112 : Evidence := chamberData% "data/chambers/c112.bin"
def c113 : Evidence := chamberData% "data/chambers/c113.bin"
def chain98 : Array Evidence := #[c98,c99,c100,c101,c102,c103,c104,c105,c106,c107,c108,c109,c110,c111,c112,c113]
theorem basis_checked_98 : Certified 4 true binB 32 48 :=
  batch_ok (cs:=chain98) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_98
