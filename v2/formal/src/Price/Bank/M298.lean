import Price.Location
import Price.Plates.H290
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line298 : Lines := momentData% "data/stats/M298.bin"
def line299 : Lines := momentData% "data/stats/M299.bin"
def box298 : Records := (combine 299 (fun _ => line298) (fun _ => line299))
theorem box298_checked : certification 298 300 Atlas.band290 layout box298 = true := by native_decide
theorem box298_ok : Statistics 298 300 layout box298 :=
  certify (fun i hl hu => Atlas.band290_correct i (by omega) (by omega)) layout_ok box298_checked
#print axioms box298_ok
end L128.Bound23.Price.BankData
