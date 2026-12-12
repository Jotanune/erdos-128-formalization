import Price.Location
import Price.Plates.H300
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line306 : Lines := momentData% "data/stats/M306.bin"
def line307 : Lines := momentData% "data/stats/M307.bin"
def line308 : Lines := momentData% "data/stats/M308.bin"
def box306 : Records := (combine 307 (fun _ => line306) (combine 308 (fun _ => line307) (fun _ => line308)))
theorem box306_checked : certification 306 309 Atlas.band300 layout box306 = true := by native_decide
theorem box306_ok : Statistics 306 309 layout box306 :=
  certify (fun i hl hu => Atlas.band300_correct i (by omega) (by omega)) layout_ok box306_checked
#print axioms box306_ok
end L128.Bound23.Price.BankData
