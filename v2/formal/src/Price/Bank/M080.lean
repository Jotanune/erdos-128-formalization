import Price.Location
import Price.Plates.H080
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line080 : Lines := momentData% "data/stats/M080.bin"
def line081 : Lines := momentData% "data/stats/M081.bin"
def line082 : Lines := momentData% "data/stats/M082.bin"
def line083 : Lines := momentData% "data/stats/M083.bin"
def line084 : Lines := momentData% "data/stats/M084.bin"
def line085 : Lines := momentData% "data/stats/M085.bin"
def line086 : Lines := momentData% "data/stats/M086.bin"
def line087 : Lines := momentData% "data/stats/M087.bin"
def line088 : Lines := momentData% "data/stats/M088.bin"
def line089 : Lines := momentData% "data/stats/M089.bin"
def box080 : Records := (combine 85 (combine 82 (combine 81 (fun _ => line080) (fun _ => line081)) (combine 83 (fun _ => line082) (combine 84 (fun _ => line083) (fun _ => line084)))) (combine 87 (combine 86 (fun _ => line085) (fun _ => line086)) (combine 88 (fun _ => line087) (combine 89 (fun _ => line088) (fun _ => line089)))))
theorem box080_checked : certification 80 90 Atlas.band080 layout box080 = true := by native_decide
theorem box080_ok : Statistics 80 90 layout box080 :=
  certify (fun i hl hu => Atlas.band080_correct i (by omega) (by omega)) layout_ok box080_checked
#print axioms box080_ok
end L128.Bound23.Price.BankData
