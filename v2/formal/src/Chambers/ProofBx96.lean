import Chambers.Receipts
import Chambers.InputsB
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c162 : Evidence := chamberData% "data/chambers/c162.bin"
def c163 : Evidence := chamberData% "data/chambers/c163.bin"
def c164 : Evidence := chamberData% "data/chambers/c164.bin"
def c165 : Evidence := chamberData% "data/chambers/c165.bin"
def c166 : Evidence := chamberData% "data/chambers/c166.bin"
def c167 : Evidence := chamberData% "data/chambers/c167.bin"
def c168 : Evidence := chamberData% "data/chambers/c168.bin"
def c169 : Evidence := chamberData% "data/chambers/c169.bin"
def c170 : Evidence := chamberData% "data/chambers/c170.bin"
def c171 : Evidence := chamberData% "data/chambers/c171.bin"
def c172 : Evidence := chamberData% "data/chambers/c172.bin"
def c173 : Evidence := chamberData% "data/chambers/c173.bin"
def c174 : Evidence := chamberData% "data/chambers/c174.bin"
def c175 : Evidence := chamberData% "data/chambers/c175.bin"
def c176 : Evidence := chamberData% "data/chambers/c176.bin"
def c177 : Evidence := chamberData% "data/chambers/c177.bin"
def chain162 : Array Evidence := #[c162,c163,c164,c165,c166,c167,c168,c169,c170,c171,c172,c173,c174,c175,c176,c177]
theorem basis_checked_162 : Certified 4 true binB 96 112 :=
  batch_ok (cs:=chain162) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_162
