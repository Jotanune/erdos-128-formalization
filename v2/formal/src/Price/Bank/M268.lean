import Price.Location
import Price.Plates.H260
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line268 : Lines := momentData% "data/stats/M268.bin"
def line269 : Lines := momentData% "data/stats/M269.bin"
def box268 : Records := (combine 269 (fun _ => line268) (fun _ => line269))
theorem box268_checked : certification 268 270 Atlas.band260 layout box268 = true := by native_decide
theorem box268_ok : Statistics 268 270 layout box268 :=
  certify (fun i hl hu => Atlas.band260_correct i (by omega) (by omega)) layout_ok box268_checked
#print axioms box268_ok
end L128.Bound23.Price.BankData
