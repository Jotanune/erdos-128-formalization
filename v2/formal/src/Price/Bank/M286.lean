import Price.Location
import Price.Plates.H280
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line286 : Lines := momentData% "data/stats/M286.bin"
def line287 : Lines := momentData% "data/stats/M287.bin"
def line288 : Lines := momentData% "data/stats/M288.bin"
def line289 : Lines := momentData% "data/stats/M289.bin"
def box286 : Records := (combine 288 (combine 287 (fun _ => line286) (fun _ => line287)) (combine 289 (fun _ => line288) (fun _ => line289)))
theorem box286_checked : certification 286 290 Atlas.band280 layout box286 = true := by native_decide
theorem box286_ok : Statistics 286 290 layout box286 :=
  certify (fun i hl hu => Atlas.band280_correct i (by omega) (by omega)) layout_ok box286_checked
#print axioms box286_ok
end L128.Bound23.Price.BankData
