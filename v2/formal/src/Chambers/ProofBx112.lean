import Chambers.Receipts
import Chambers.InputsB
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def c178 : Evidence := chamberData% "data/chambers/c178.bin"
def c179 : Evidence := chamberData% "data/chambers/c179.bin"
def c180 : Evidence := chamberData% "data/chambers/c180.bin"
def c181 : Evidence := chamberData% "data/chambers/c181.bin"
def c182 : Evidence := chamberData% "data/chambers/c182.bin"
def c183 : Evidence := chamberData% "data/chambers/c183.bin"
def c184 : Evidence := chamberData% "data/chambers/c184.bin"
def c185 : Evidence := chamberData% "data/chambers/c185.bin"
def c186 : Evidence := chamberData% "data/chambers/c186.bin"
def c187 : Evidence := chamberData% "data/chambers/c187.bin"
def c188 : Evidence := chamberData% "data/chambers/c188.bin"
def c189 : Evidence := chamberData% "data/chambers/c189.bin"
def c190 : Evidence := chamberData% "data/chambers/c190.bin"
def c191 : Evidence := chamberData% "data/chambers/c191.bin"
def c192 : Evidence := chamberData% "data/chambers/c192.bin"
def c193 : Evidence := chamberData% "data/chambers/c193.bin"
def chain178 : Array Evidence := #[c178,c179,c180,c181,c182,c183,c184,c185,c186,c187,c188,c189,c190,c191,c192,c193]
theorem basis_checked_178 : Certified 4 true binB 112 128 :=
  batch_ok (cs:=chain178) (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.basis_checked_178
