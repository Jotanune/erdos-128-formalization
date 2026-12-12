import Price.Location
import Price.Plates.H060
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line067 : Lines := momentData% "data/stats/M067.bin"
def line068 : Lines := momentData% "data/stats/M068.bin"
def line069 : Lines := momentData% "data/stats/M069.bin"
def box067 : Records := (combine 68 (fun _ => line067) (combine 69 (fun _ => line068) (fun _ => line069)))
theorem box067_checked : certification 67 70 Atlas.band060 layout box067 = true := by native_decide
theorem box067_ok : Statistics 67 70 layout box067 :=
  certify (fun i hl hu => Atlas.band060_correct i (by omega) (by omega)) layout_ok box067_checked
#print axioms box067_ok
end L128.Bound23.Price.BankData
