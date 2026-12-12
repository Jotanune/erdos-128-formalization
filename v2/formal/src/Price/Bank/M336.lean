import Price.Location
import Price.Plates.H330
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line336 : Lines := momentData% "data/stats/M336.bin"
def line337 : Lines := momentData% "data/stats/M337.bin"
def line338 : Lines := momentData% "data/stats/M338.bin"
def line339 : Lines := momentData% "data/stats/M339.bin"
def box336 : Records := (combine 338 (combine 337 (fun _ => line336) (fun _ => line337)) (combine 339 (fun _ => line338) (fun _ => line339)))
theorem box336_checked : certification 336 340 Atlas.band330 layout box336 = true := by native_decide
theorem box336_ok : Statistics 336 340 layout box336 :=
  certify (fun i hl hu => Atlas.band330_correct i (by omega) (by omega)) layout_ok box336_checked
#print axioms box336_ok
end L128.Bound23.Price.BankData
