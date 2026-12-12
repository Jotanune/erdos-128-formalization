import Chambers.Receipts
import Chambers.InputsB
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c194 : Evidence := chamberData% "data/chambers/c194.bin"
def c195 : Evidence := chamberData% "data/chambers/c195.bin"
def c196 : Evidence := chamberData% "data/chambers/c196.bin"
def c197 : Evidence := chamberData% "data/chambers/c197.bin"
def c198 : Evidence := chamberData% "data/chambers/c198.bin"
def c199 : Evidence := chamberData% "data/chambers/c199.bin"
def c200 : Evidence := chamberData% "data/chambers/c200.bin"
def c201 : Evidence := chamberData% "data/chambers/c201.bin"
def c202 : Evidence := chamberData% "data/chambers/c202.bin"
def c203 : Evidence := chamberData% "data/chambers/c203.bin"
def c204 : Evidence := chamberData% "data/chambers/c204.bin"
def c205 : Evidence := chamberData% "data/chambers/c205.bin"
def c206 : Evidence := chamberData% "data/chambers/c206.bin"
def c207 : Evidence := chamberData% "data/chambers/c207.bin"
def c208 : Evidence := chamberData% "data/chambers/c208.bin"
def c209 : Evidence := chamberData% "data/chambers/c209.bin"
def chain194 : Array Evidence := #[c194,c195,c196,c197,c198,c199,c200,c201,c202,c203,c204,c205,c206,c207,c208,c209]
theorem basis_checked_194 : Certified 4 true binB 128 144 :=
  batch_ok (cs:=chain194) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_194
