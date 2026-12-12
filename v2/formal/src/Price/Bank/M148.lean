import Price.Location
import Price.Plates.H140
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line148 : Lines := momentData% "data/stats/M148.bin"
def line149 : Lines := momentData% "data/stats/M149.bin"
def box148 : Records := (combine 149 (fun _ => line148) (fun _ => line149))
theorem box148_checked : certification 148 150 Atlas.band140 layout box148 = true := by native_decide
theorem box148_ok : Statistics 148 150 layout box148 :=
  certify (fun i hl hu => Atlas.band140_correct i (by omega) (by omega)) layout_ok box148_checked
#print axioms box148_ok
end L128.Bound23.Price.BankData
