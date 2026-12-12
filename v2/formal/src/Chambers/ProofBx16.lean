import Chambers.Receipts
import Chambers.InputsB
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c82 : Evidence := chamberData% "data/chambers/c82.bin"
def c83 : Evidence := chamberData% "data/chambers/c83.bin"
def c84 : Evidence := chamberData% "data/chambers/c84.bin"
def c85 : Evidence := chamberData% "data/chambers/c85.bin"
def c86 : Evidence := chamberData% "data/chambers/c86.bin"
def c87 : Evidence := chamberData% "data/chambers/c87.bin"
def c88 : Evidence := chamberData% "data/chambers/c88.bin"
def c89 : Evidence := chamberData% "data/chambers/c89.bin"
def c90 : Evidence := chamberData% "data/chambers/c90.bin"
def c91 : Evidence := chamberData% "data/chambers/c91.bin"
def c92 : Evidence := chamberData% "data/chambers/c92.bin"
def c93 : Evidence := chamberData% "data/chambers/c93.bin"
def c94 : Evidence := chamberData% "data/chambers/c94.bin"
def c95 : Evidence := chamberData% "data/chambers/c95.bin"
def c96 : Evidence := chamberData% "data/chambers/c96.bin"
def c97 : Evidence := chamberData% "data/chambers/c97.bin"
def chain82 : Array Evidence := #[c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,c96,c97]
theorem basis_checked_82 : Certified 4 true binB 16 32 :=
  batch_ok (cs:=chain82) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_82
