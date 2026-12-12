import Price.Location
import Price.Plates.H130
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line130 : Lines := momentData% "data/stats/M130.bin"
def line131 : Lines := momentData% "data/stats/M131.bin"
def line132 : Lines := momentData% "data/stats/M132.bin"
def line133 : Lines := momentData% "data/stats/M133.bin"
def line134 : Lines := momentData% "data/stats/M134.bin"
def line135 : Lines := momentData% "data/stats/M135.bin"
def line136 : Lines := momentData% "data/stats/M136.bin"
def line137 : Lines := momentData% "data/stats/M137.bin"
def line138 : Lines := momentData% "data/stats/M138.bin"
def line139 : Lines := momentData% "data/stats/M139.bin"
def box130 : Records := (combine 135 (combine 132 (combine 131 (fun _ => line130) (fun _ => line131)) (combine 133 (fun _ => line132) (combine 134 (fun _ => line133) (fun _ => line134)))) (combine 137 (combine 136 (fun _ => line135) (fun _ => line136)) (combine 138 (fun _ => line137) (combine 139 (fun _ => line138) (fun _ => line139)))))
theorem box130_checked : certification 130 140 Atlas.band130 layout box130 = true := by native_decide
theorem box130_ok : Statistics 130 140 layout box130 :=
  certify (fun i hl hu => Atlas.band130_correct i (by omega) (by omega)) layout_ok box130_checked
#print axioms box130_ok
end L128.Bound23.Price.BankData
