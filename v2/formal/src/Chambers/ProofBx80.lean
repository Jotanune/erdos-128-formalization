import Chambers.Receipts
import Chambers.InputsB
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c146 : Evidence := chamberData% "data/chambers/c146.bin"
def c147 : Evidence := chamberData% "data/chambers/c147.bin"
def c148 : Evidence := chamberData% "data/chambers/c148.bin"
def c149 : Evidence := chamberData% "data/chambers/c149.bin"
def c150 : Evidence := chamberData% "data/chambers/c150.bin"
def c151 : Evidence := chamberData% "data/chambers/c151.bin"
def c152 : Evidence := chamberData% "data/chambers/c152.bin"
def c153 : Evidence := chamberData% "data/chambers/c153.bin"
def c154 : Evidence := chamberData% "data/chambers/c154.bin"
def c155 : Evidence := chamberData% "data/chambers/c155.bin"
def c156 : Evidence := chamberData% "data/chambers/c156.bin"
def c157 : Evidence := chamberData% "data/chambers/c157.bin"
def c158 : Evidence := chamberData% "data/chambers/c158.bin"
def c159 : Evidence := chamberData% "data/chambers/c159.bin"
def c160 : Evidence := chamberData% "data/chambers/c160.bin"
def c161 : Evidence := chamberData% "data/chambers/c161.bin"
def chain146 : Array Evidence := #[c146,c147,c148,c149,c150,c151,c152,c153,c154,c155,c156,c157,c158,c159,c160,c161]
theorem basis_checked_146 : Certified 4 true binB 80 96 :=
  batch_ok (cs:=chain146) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_146
