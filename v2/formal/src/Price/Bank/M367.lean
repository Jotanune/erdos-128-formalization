import Price.Location
import Price.Plates.H360
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line367 : Lines := momentData% "data/stats/M367.bin"
def line368 : Lines := momentData% "data/stats/M368.bin"
def line369 : Lines := momentData% "data/stats/M369.bin"
def box367 : Records := (combine 368 (fun _ => line367) (combine 369 (fun _ => line368) (fun _ => line369)))
theorem box367_checked : certification 367 370 Atlas.band360 layout box367 = true := by native_decide
theorem box367_ok : Statistics 367 370 layout box367 :=
  certify (fun i hl hu => Atlas.band360_correct i (by omega) (by omega)) layout_ok box367_checked
#print axioms box367_ok
end L128.Bound23.Price.BankData
