import Price.Location
import Price.Plates.H370
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line370 : Lines := momentData% "data/stats/M370.bin"
def line371 : Lines := momentData% "data/stats/M371.bin"
def line372 : Lines := momentData% "data/stats/M372.bin"
def line373 : Lines := momentData% "data/stats/M373.bin"
def line374 : Lines := momentData% "data/stats/M374.bin"
def line375 : Lines := momentData% "data/stats/M375.bin"
def line376 : Lines := momentData% "data/stats/M376.bin"
def box370 : Records := (combine 373 (combine 371 (fun _ => line370) (combine 372 (fun _ => line371) (fun _ => line372))) (combine 375 (combine 374 (fun _ => line373) (fun _ => line374)) (combine 376 (fun _ => line375) (fun _ => line376))))
theorem box370_checked : certification 370 377 Atlas.band370 layout box370 = true := by native_decide
theorem box370_ok : Statistics 370 377 layout box370 :=
  certify (fun i hl hu => Atlas.band370_correct i (by omega) (by omega)) layout_ok box370_checked
#print axioms box370_ok
end L128.Bound23.Price.BankData
