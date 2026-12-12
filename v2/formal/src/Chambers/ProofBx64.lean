import Chambers.Receipts
import Chambers.InputsB
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c130 : Evidence := chamberData% "data/chambers/c130.bin"
def c131 : Evidence := chamberData% "data/chambers/c131.bin"
def c132 : Evidence := chamberData% "data/chambers/c132.bin"
def c133 : Evidence := chamberData% "data/chambers/c133.bin"
def c134 : Evidence := chamberData% "data/chambers/c134.bin"
def c135 : Evidence := chamberData% "data/chambers/c135.bin"
def c136 : Evidence := chamberData% "data/chambers/c136.bin"
def c137 : Evidence := chamberData% "data/chambers/c137.bin"
def c138 : Evidence := chamberData% "data/chambers/c138.bin"
def c139 : Evidence := chamberData% "data/chambers/c139.bin"
def c140 : Evidence := chamberData% "data/chambers/c140.bin"
def c141 : Evidence := chamberData% "data/chambers/c141.bin"
def c142 : Evidence := chamberData% "data/chambers/c142.bin"
def c143 : Evidence := chamberData% "data/chambers/c143.bin"
def c144 : Evidence := chamberData% "data/chambers/c144.bin"
def c145 : Evidence := chamberData% "data/chambers/c145.bin"
def chain130 : Array Evidence := #[c130,c131,c132,c133,c134,c135,c136,c137,c138,c139,c140,c141,c142,c143,c144,c145]
theorem basis_checked_130 : Certified 4 true binB 64 80 :=
  batch_ok (cs:=chain130) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_130
