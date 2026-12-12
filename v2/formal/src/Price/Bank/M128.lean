import Price.Location
import Price.Plates.H120
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line128 : Lines := momentData% "data/stats/M128.bin"
def line129 : Lines := momentData% "data/stats/M129.bin"
def box128 : Records := (combine 129 (fun _ => line128) (fun _ => line129))
theorem box128_checked : certification 128 130 Atlas.band120 layout box128 = true := by native_decide
theorem box128_ok : Statistics 128 130 layout box128 :=
  certify (fun i hl hu => Atlas.band120_correct i (by omega) (by omega)) layout_ok box128_checked
#print axioms box128_ok
end L128.Bound23.Price.BankData
