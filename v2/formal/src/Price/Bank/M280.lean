import Price.Location
import Price.Plates.H280
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line280 : Lines := momentData% "data/stats/M280.bin"
def line281 : Lines := momentData% "data/stats/M281.bin"
def line282 : Lines := momentData% "data/stats/M282.bin"
def line283 : Lines := momentData% "data/stats/M283.bin"
def line284 : Lines := momentData% "data/stats/M284.bin"
def line285 : Lines := momentData% "data/stats/M285.bin"
def box280 : Records := (combine 283 (combine 281 (fun _ => line280) (combine 282 (fun _ => line281) (fun _ => line282))) (combine 284 (fun _ => line283) (combine 285 (fun _ => line284) (fun _ => line285))))
theorem box280_checked : certification 280 286 Atlas.band280 layout box280 = true := by native_decide
theorem box280_ok : Statistics 280 286 layout box280 :=
  certify (fun i hl hu => Atlas.band280_correct i (by omega) (by omega)) layout_ok box280_checked
#print axioms box280_ok
end L128.Bound23.Price.BankData
