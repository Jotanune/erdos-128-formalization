import Price.Location
import Price.Plates.H230
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line238 : Lines := momentData% "data/stats/M238.bin"
def line239 : Lines := momentData% "data/stats/M239.bin"
def box238 : Records := (combine 239 (fun _ => line238) (fun _ => line239))
theorem box238_checked : certification 238 240 Atlas.band230 layout box238 = true := by native_decide
theorem box238_ok : Statistics 238 240 layout box238 :=
  certify (fun i hl hu => Atlas.band230_correct i (by omega) (by omega)) layout_ok box238_checked
#print axioms box238_ok
end L128.Bound23.Price.BankData
