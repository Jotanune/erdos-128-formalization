import Price.Location
import Price.Plates.H050
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line050 : Lines := momentData% "data/stats/M050.bin"
def line051 : Lines := momentData% "data/stats/M051.bin"
def line052 : Lines := momentData% "data/stats/M052.bin"
def line053 : Lines := momentData% "data/stats/M053.bin"
def line054 : Lines := momentData% "data/stats/M054.bin"
def box050 : Records := (combine 52 (combine 51 (fun _ => line050) (fun _ => line051)) (combine 53 (fun _ => line052) (combine 54 (fun _ => line053) (fun _ => line054))))
theorem box050_checked : certification 50 55 Atlas.band050 layout box050 = true := by native_decide
theorem box050_ok : Statistics 50 55 layout box050 :=
  certify (fun i hl hu => Atlas.band050_correct i (by omega) (by omega)) layout_ok box050_checked
#print axioms box050_ok
end L128.Bound23.Price.BankData
