import Price.Location
import Price.Plates.H300
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line304 : Lines := momentData% "data/stats/M304.bin"
def line305 : Lines := momentData% "data/stats/M305.bin"
def box304 : Records := (combine 305 (fun _ => line304) (fun _ => line305))
theorem box304_checked : certification 304 306 Atlas.band300 layout box304 = true := by native_decide
theorem box304_ok : Statistics 304 306 layout box304 :=
  certify (fun i hl hu => Atlas.band300_correct i (by omega) (by omega)) layout_ok box304_checked
#print axioms box304_ok
end L128.Bound23.Price.BankData
