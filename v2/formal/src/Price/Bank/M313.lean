import Price.Location
import Price.Plates.H310
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line313 : Lines := momentData% "data/stats/M313.bin"
def line314 : Lines := momentData% "data/stats/M314.bin"
def box313 : Records := (combine 314 (fun _ => line313) (fun _ => line314))
theorem box313_checked : certification 313 315 Atlas.band310 layout box313 = true := by native_decide
theorem box313_ok : Statistics 313 315 layout box313 :=
  certify (fun i hl hu => Atlas.band310_correct i (by omega) (by omega)) layout_ok box313_checked
#print axioms box313_ok
end L128.Bound23.Price.BankData
