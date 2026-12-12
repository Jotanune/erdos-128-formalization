import Price.Location
import Price.Plates.H390
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line390 : Lines := momentData% "data/stats/M390.bin"
def line391 : Lines := momentData% "data/stats/M391.bin"
def line392 : Lines := momentData% "data/stats/M392.bin"
def line393 : Lines := momentData% "data/stats/M393.bin"
def line394 : Lines := momentData% "data/stats/M394.bin"
def line395 : Lines := momentData% "data/stats/M395.bin"
def line396 : Lines := momentData% "data/stats/M396.bin"
def line397 : Lines := momentData% "data/stats/M397.bin"
def line398 : Lines := momentData% "data/stats/M398.bin"
def line399 : Lines := momentData% "data/stats/M399.bin"
def box390 : Records := (combine 395 (combine 392 (combine 391 (fun _ => line390) (fun _ => line391)) (combine 393 (fun _ => line392) (combine 394 (fun _ => line393) (fun _ => line394)))) (combine 397 (combine 396 (fun _ => line395) (fun _ => line396)) (combine 398 (fun _ => line397) (combine 399 (fun _ => line398) (fun _ => line399)))))
theorem box390_checked : certification 390 400 Atlas.band390 layout box390 = true := by native_decide
theorem box390_ok : Statistics 390 400 layout box390 :=
  certify (fun i hl hu => Atlas.band390_correct i (by omega) (by omega)) layout_ok box390_checked
#print axioms box390_ok
end L128.Bound23.Price.BankData
