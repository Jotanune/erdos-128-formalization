import Price.Location
import Price.Plates.H040
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line049 : Lines := momentData% "data/stats/M049.bin"
def box049 : Records := (fun _ => line049)
theorem box049_checked : certification 49 50 Atlas.band040 layout box049 = true := by native_decide
theorem box049_ok : Statistics 49 50 layout box049 :=
  certify (fun i hl hu => Atlas.band040_correct i (by omega) (by omega)) layout_ok box049_checked
#print axioms box049_ok
end L128.Bound23.Price.BankData
