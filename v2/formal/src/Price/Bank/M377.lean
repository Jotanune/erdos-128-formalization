import Price.Location
import Price.Plates.H370
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line377 : Lines := momentData% "data/stats/M377.bin"
def line378 : Lines := momentData% "data/stats/M378.bin"
def line379 : Lines := momentData% "data/stats/M379.bin"
def box377 : Records := (combine 378 (fun _ => line377) (combine 379 (fun _ => line378) (fun _ => line379)))
theorem box377_checked : certification 377 380 Atlas.band370 layout box377 = true := by native_decide
theorem box377_ok : Statistics 377 380 layout box377 :=
  certify (fun i hl hu => Atlas.band370_correct i (by omega) (by omega)) layout_ok box377_checked
#print axioms box377_ok
end L128.Bound23.Price.BankData
