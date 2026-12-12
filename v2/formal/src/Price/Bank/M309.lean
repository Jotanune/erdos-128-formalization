import Price.Location
import Price.Plates.H300
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line309 : Lines := momentData% "data/stats/M309.bin"
def box309 : Records := (fun _ => line309)
theorem box309_checked : certification 309 310 Atlas.band300 layout box309 = true := by native_decide
theorem box309_ok : Statistics 309 310 layout box309 :=
  certify (fun i hl hu => Atlas.band300_correct i (by omega) (by omega)) layout_ok box309_checked
#print axioms box309_ok
end L128.Bound23.Price.BankData
