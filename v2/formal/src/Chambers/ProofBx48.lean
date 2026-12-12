import Chambers.Receipts
import Chambers.InputsB
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c114 : Evidence := chamberData% "data/chambers/c114.bin"
def c115 : Evidence := chamberData% "data/chambers/c115.bin"
def c116 : Evidence := chamberData% "data/chambers/c116.bin"
def c117 : Evidence := chamberData% "data/chambers/c117.bin"
def c118 : Evidence := chamberData% "data/chambers/c118.bin"
def c119 : Evidence := chamberData% "data/chambers/c119.bin"
def c120 : Evidence := chamberData% "data/chambers/c120.bin"
def c121 : Evidence := chamberData% "data/chambers/c121.bin"
def c122 : Evidence := chamberData% "data/chambers/c122.bin"
def c123 : Evidence := chamberData% "data/chambers/c123.bin"
def c124 : Evidence := chamberData% "data/chambers/c124.bin"
def c125 : Evidence := chamberData% "data/chambers/c125.bin"
def c126 : Evidence := chamberData% "data/chambers/c126.bin"
def c127 : Evidence := chamberData% "data/chambers/c127.bin"
def c128 : Evidence := chamberData% "data/chambers/c128.bin"
def c129 : Evidence := chamberData% "data/chambers/c129.bin"
def chain114 : Array Evidence := #[c114,c115,c116,c117,c118,c119,c120,c121,c122,c123,c124,c125,c126,c127,c128,c129]
theorem basis_checked_114 : Certified 4 true binB 48 64 :=
  batch_ok (cs:=chain114) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_114
