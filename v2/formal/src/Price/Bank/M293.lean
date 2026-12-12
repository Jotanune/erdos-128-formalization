import Price.Location
import Price.Plates.H290
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line293 : Lines := momentData% "data/stats/M293.bin"
def line294 : Lines := momentData% "data/stats/M294.bin"
def line295 : Lines := momentData% "data/stats/M295.bin"
def line296 : Lines := momentData% "data/stats/M296.bin"
def line297 : Lines := momentData% "data/stats/M297.bin"
def box293 : Records := (combine 295 (combine 294 (fun _ => line293) (fun _ => line294)) (combine 296 (fun _ => line295) (combine 297 (fun _ => line296) (fun _ => line297))))
theorem box293_checked : certification 293 298 Atlas.band290 layout box293 = true := by native_decide
theorem box293_ok : Statistics 293 298 layout box293 :=
  certify (fun i hl hu => Atlas.band290_correct i (by omega) (by omega)) layout_ok box293_checked
#print axioms box293_ok
end L128.Bound23.Price.BankData
