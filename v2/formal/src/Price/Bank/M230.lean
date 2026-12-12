import Price.Location
import Price.Plates.H230
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line230 : Lines := momentData% "data/stats/M230.bin"
def line231 : Lines := momentData% "data/stats/M231.bin"
def line232 : Lines := momentData% "data/stats/M232.bin"
def line233 : Lines := momentData% "data/stats/M233.bin"
def line234 : Lines := momentData% "data/stats/M234.bin"
def line235 : Lines := momentData% "data/stats/M235.bin"
def line236 : Lines := momentData% "data/stats/M236.bin"
def line237 : Lines := momentData% "data/stats/M237.bin"
def box230 : Records := (combine 234 (combine 232 (combine 231 (fun _ => line230) (fun _ => line231)) (combine 233 (fun _ => line232) (fun _ => line233))) (combine 236 (combine 235 (fun _ => line234) (fun _ => line235)) (combine 237 (fun _ => line236) (fun _ => line237))))
theorem box230_checked : certification 230 238 Atlas.band230 layout box230 = true := by native_decide
theorem box230_ok : Statistics 230 238 layout box230 :=
  certify (fun i hl hu => Atlas.band230_correct i (by omega) (by omega)) layout_ok box230_checked
#print axioms box230_ok
end L128.Bound23.Price.BankData
