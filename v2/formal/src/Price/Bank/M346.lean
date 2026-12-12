import Price.Location
import Price.Plates.H340
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line346 : Lines := momentData% "data/stats/M346.bin"
def line347 : Lines := momentData% "data/stats/M347.bin"
def line348 : Lines := momentData% "data/stats/M348.bin"
def box346 : Records := (combine 347 (fun _ => line346) (combine 348 (fun _ => line347) (fun _ => line348)))
theorem box346_checked : certification 346 349 Atlas.band340 layout box346 = true := by native_decide
theorem box346_ok : Statistics 346 349 layout box346 :=
  certify (fun i hl hu => Atlas.band340_correct i (by omega) (by omega)) layout_ok box346_checked
#print axioms box346_ok
end L128.Bound23.Price.BankData
