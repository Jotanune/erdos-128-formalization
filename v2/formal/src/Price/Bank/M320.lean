import Price.Location
import Price.Plates.H320
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line320 : Lines := momentData% "data/stats/M320.bin"
def line321 : Lines := momentData% "data/stats/M321.bin"
def line322 : Lines := momentData% "data/stats/M322.bin"
def line323 : Lines := momentData% "data/stats/M323.bin"
def line324 : Lines := momentData% "data/stats/M324.bin"
def line325 : Lines := momentData% "data/stats/M325.bin"
def line326 : Lines := momentData% "data/stats/M326.bin"
def line327 : Lines := momentData% "data/stats/M327.bin"
def box320 : Records := (combine 324 (combine 322 (combine 321 (fun _ => line320) (fun _ => line321)) (combine 323 (fun _ => line322) (fun _ => line323))) (combine 326 (combine 325 (fun _ => line324) (fun _ => line325)) (combine 327 (fun _ => line326) (fun _ => line327))))
theorem box320_checked : certification 320 328 Atlas.band320 layout box320 = true := by native_decide
theorem box320_ok : Statistics 320 328 layout box320 :=
  certify (fun i hl hu => Atlas.band320_correct i (by omega) (by omega)) layout_ok box320_checked
#print axioms box320_ok
end L128.Bound23.Price.BankData
