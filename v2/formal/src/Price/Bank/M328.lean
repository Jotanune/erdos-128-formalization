import Price.Location
import Price.Plates.H320
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line328 : Lines := momentData% "data/stats/M328.bin"
def line329 : Lines := momentData% "data/stats/M329.bin"
def box328 : Records := (combine 329 (fun _ => line328) (fun _ => line329))
theorem box328_checked : certification 328 330 Atlas.band320 layout box328 = true := by native_decide
theorem box328_ok : Statistics 328 330 layout box328 :=
  certify (fun i hl hu => Atlas.band320_correct i (by omega) (by omega)) layout_ok box328_checked
#print axioms box328_ok
end L128.Bound23.Price.BankData
