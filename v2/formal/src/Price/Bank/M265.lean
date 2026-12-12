import Price.Location
import Price.Plates.H260
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line265 : Lines := momentData% "data/stats/M265.bin"
def line266 : Lines := momentData% "data/stats/M266.bin"
def line267 : Lines := momentData% "data/stats/M267.bin"
def box265 : Records := (combine 266 (fun _ => line265) (combine 267 (fun _ => line266) (fun _ => line267)))
theorem box265_checked : certification 265 268 Atlas.band260 layout box265 = true := by native_decide
theorem box265_ok : Statistics 265 268 layout box265 :=
  certify (fun i hl hu => Atlas.band260_correct i (by omega) (by omega)) layout_ok box265_checked
#print axioms box265_ok
end L128.Bound23.Price.BankData
