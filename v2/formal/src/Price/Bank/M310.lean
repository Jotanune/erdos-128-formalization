import Price.Location
import Price.Plates.H310
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line310 : Lines := momentData% "data/stats/M310.bin"
def line311 : Lines := momentData% "data/stats/M311.bin"
def line312 : Lines := momentData% "data/stats/M312.bin"
def box310 : Records := (combine 311 (fun _ => line310) (combine 312 (fun _ => line311) (fun _ => line312)))
theorem box310_checked : certification 310 313 Atlas.band310 layout box310 = true := by native_decide
theorem box310_ok : Statistics 310 313 layout box310 :=
  certify (fun i hl hu => Atlas.band310_correct i (by omega) (by omega)) layout_ok box310_checked
#print axioms box310_ok
end L128.Bound23.Price.BankData
