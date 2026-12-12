import Chambers.Receipts
import Chambers.Fifth
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c48 : Evidence := chamberData% "data/chambers/c48.bin"
def c49 : Evidence := chamberData% "data/chambers/c49.bin"
def c50 : Evidence := chamberData% "data/chambers/c50.bin"
def c51 : Evidence := chamberData% "data/chambers/c51.bin"
def c52 : Evidence := chamberData% "data/chambers/c52.bin"
def c53 : Evidence := chamberData% "data/chambers/c53.bin"
def c54 : Evidence := chamberData% "data/chambers/c54.bin"
def c55 : Evidence := chamberData% "data/chambers/c55.bin"
def c56 : Evidence := chamberData% "data/chambers/c56.bin"
def c57 : Evidence := chamberData% "data/chambers/c57.bin"
def c58 : Evidence := chamberData% "data/chambers/c58.bin"
def c59 : Evidence := chamberData% "data/chambers/c59.bin"
def c60 : Evidence := chamberData% "data/chambers/c60.bin"
def c61 : Evidence := chamberData% "data/chambers/c61.bin"
def c62 : Evidence := chamberData% "data/chambers/c62.bin"
def c63 : Evidence := chamberData% "data/chambers/c63.bin"
def chain48 : Array Evidence := #[c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63]
theorem basis_checked_48 : Certified 5 false bin5 48 64 :=
  batch_ok (cs:=chain48) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_48
