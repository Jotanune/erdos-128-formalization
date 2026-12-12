import Price.Location
import Price.Plates.H330
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line330 : Lines := momentData% "data/stats/M330.bin"
def line331 : Lines := momentData% "data/stats/M331.bin"
def line332 : Lines := momentData% "data/stats/M332.bin"
def line333 : Lines := momentData% "data/stats/M333.bin"
def line334 : Lines := momentData% "data/stats/M334.bin"
def line335 : Lines := momentData% "data/stats/M335.bin"
def box330 : Records := (combine 333 (combine 331 (fun _ => line330) (combine 332 (fun _ => line331) (fun _ => line332))) (combine 334 (fun _ => line333) (combine 335 (fun _ => line334) (fun _ => line335))))
theorem box330_checked : certification 330 336 Atlas.band330 layout box330 = true := by native_decide
theorem box330_ok : Statistics 330 336 layout box330 :=
  certify (fun i hl hu => Atlas.band330_correct i (by omega) (by omega)) layout_ok box330_checked
#print axioms box330_ok
end L128.Bound23.Price.BankData
