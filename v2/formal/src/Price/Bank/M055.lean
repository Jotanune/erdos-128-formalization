import Price.Location
import Price.Plates.H050
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line055 : Lines := momentData% "data/stats/M055.bin"
def line056 : Lines := momentData% "data/stats/M056.bin"
def line057 : Lines := momentData% "data/stats/M057.bin"
def line058 : Lines := momentData% "data/stats/M058.bin"
def line059 : Lines := momentData% "data/stats/M059.bin"
def box055 : Records := (combine 57 (combine 56 (fun _ => line055) (fun _ => line056)) (combine 58 (fun _ => line057) (combine 59 (fun _ => line058) (fun _ => line059))))
theorem box055_checked : certification 55 60 Atlas.band050 layout box055 = true := by native_decide
theorem box055_ok : Statistics 55 60 layout box055 :=
  certify (fun i hl hu => Atlas.band050_correct i (by omega) (by omega)) layout_ok box055_checked
#print axioms box055_ok
end L128.Bound23.Price.BankData
