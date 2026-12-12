import Price.Location
import Price.Plates.H200
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line207 : Lines := momentData% "data/stats/M207.bin"
def line208 : Lines := momentData% "data/stats/M208.bin"
def line209 : Lines := momentData% "data/stats/M209.bin"
def box207 : Records := (combine 208 (fun _ => line207) (combine 209 (fun _ => line208) (fun _ => line209)))
theorem box207_checked : certification 207 210 Atlas.band200 layout box207 = true := by native_decide
theorem box207_ok : Statistics 207 210 layout box207 :=
  certify (fun i hl hu => Atlas.band200_correct i (by omega) (by omega)) layout_ok box207_checked
#print axioms box207_ok
end L128.Bound23.Price.BankData
