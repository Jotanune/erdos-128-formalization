import Price.Location
import Price.Plates.H120
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line120 : Lines := momentData% "data/stats/M120.bin"
def line121 : Lines := momentData% "data/stats/M121.bin"
def line122 : Lines := momentData% "data/stats/M122.bin"
def line123 : Lines := momentData% "data/stats/M123.bin"
def box120 : Records := (combine 122 (combine 121 (fun _ => line120) (fun _ => line121)) (combine 123 (fun _ => line122) (fun _ => line123)))
theorem box120_checked : certification 120 124 Atlas.band120 layout box120 = true := by native_decide
theorem box120_ok : Statistics 120 124 layout box120 :=
  certify (fun i hl hu => Atlas.band120_correct i (by omega) (by omega)) layout_ok box120_checked
#print axioms box120_ok
end L128.Bound23.Price.BankData
