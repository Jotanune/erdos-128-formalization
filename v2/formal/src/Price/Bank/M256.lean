import Price.Location
import Price.Plates.H250
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line256 : Lines := momentData% "data/stats/M256.bin"
def line257 : Lines := momentData% "data/stats/M257.bin"
def line258 : Lines := momentData% "data/stats/M258.bin"
def line259 : Lines := momentData% "data/stats/M259.bin"
def box256 : Records := (combine 258 (combine 257 (fun _ => line256) (fun _ => line257)) (combine 259 (fun _ => line258) (fun _ => line259)))
theorem box256_checked : certification 256 260 Atlas.band250 layout box256 = true := by native_decide
theorem box256_ok : Statistics 256 260 layout box256 :=
  certify (fun i hl hu => Atlas.band250_correct i (by omega) (by omega)) layout_ok box256_checked
#print axioms box256_ok
end L128.Bound23.Price.BankData
