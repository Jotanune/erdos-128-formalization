import Price.Location
import Price.Plates.H380
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line380 : Lines := momentData% "data/stats/M380.bin"
def line381 : Lines := momentData% "data/stats/M381.bin"
def line382 : Lines := momentData% "data/stats/M382.bin"
def box380 : Records := (combine 381 (fun _ => line380) (combine 382 (fun _ => line381) (fun _ => line382)))
theorem box380_checked : certification 380 383 Atlas.band380 layout box380 = true := by native_decide
theorem box380_ok : Statistics 380 383 layout box380 :=
  certify (fun i hl hu => Atlas.band380_correct i (by omega) (by omega)) layout_ok box380_checked
#print axioms box380_ok
end L128.Bound23.Price.BankData
