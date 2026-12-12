import Price.Location
import Price.Plates.H360
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line360 : Lines := momentData% "data/stats/M360.bin"
def line361 : Lines := momentData% "data/stats/M361.bin"
def line362 : Lines := momentData% "data/stats/M362.bin"
def line363 : Lines := momentData% "data/stats/M363.bin"
def line364 : Lines := momentData% "data/stats/M364.bin"
def line365 : Lines := momentData% "data/stats/M365.bin"
def line366 : Lines := momentData% "data/stats/M366.bin"
def box360 : Records := (combine 363 (combine 361 (fun _ => line360) (combine 362 (fun _ => line361) (fun _ => line362))) (combine 365 (combine 364 (fun _ => line363) (fun _ => line364)) (combine 366 (fun _ => line365) (fun _ => line366))))
theorem box360_checked : certification 360 367 Atlas.band360 layout box360 = true := by native_decide
theorem box360_ok : Statistics 360 367 layout box360 :=
  certify (fun i hl hu => Atlas.band360_correct i (by omega) (by omega)) layout_ok box360_checked
#print axioms box360_ok
end L128.Bound23.Price.BankData
