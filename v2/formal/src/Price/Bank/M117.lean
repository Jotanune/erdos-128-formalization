import Price.Location
import Price.Plates.H110
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line117 : Lines := momentData% "data/stats/M117.bin"
def line118 : Lines := momentData% "data/stats/M118.bin"
def line119 : Lines := momentData% "data/stats/M119.bin"
def box117 : Records := (combine 118 (fun _ => line117) (combine 119 (fun _ => line118) (fun _ => line119)))
theorem box117_checked : certification 117 120 Atlas.band110 layout box117 = true := by native_decide
theorem box117_ok : Statistics 117 120 layout box117 :=
  certify (fun i hl hu => Atlas.band110_correct i (by omega) (by omega)) layout_ok box117_checked
#print axioms box117_ok
end L128.Bound23.Price.BankData
