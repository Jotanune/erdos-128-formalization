import Price.Location
import Price.Plates.H340
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line349 : Lines := momentData% "data/stats/M349.bin"
def box349 : Records := (fun _ => line349)
theorem box349_checked : certification 349 350 Atlas.band340 layout box349 = true := by native_decide
theorem box349_ok : Statistics 349 350 layout box349 :=
  certify (fun i hl hu => Atlas.band340_correct i (by omega) (by omega)) layout_ok box349_checked
#print axioms box349_ok
end L128.Bound23.Price.BankData
