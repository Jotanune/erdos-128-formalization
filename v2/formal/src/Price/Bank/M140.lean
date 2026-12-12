import Price.Location
import Price.Plates.H140
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line140 : Lines := momentData% "data/stats/M140.bin"
def line141 : Lines := momentData% "data/stats/M141.bin"
def line142 : Lines := momentData% "data/stats/M142.bin"
def line143 : Lines := momentData% "data/stats/M143.bin"
def line144 : Lines := momentData% "data/stats/M144.bin"
def line145 : Lines := momentData% "data/stats/M145.bin"
def line146 : Lines := momentData% "data/stats/M146.bin"
def line147 : Lines := momentData% "data/stats/M147.bin"
def box140 : Records := (combine 144 (combine 142 (combine 141 (fun _ => line140) (fun _ => line141)) (combine 143 (fun _ => line142) (fun _ => line143))) (combine 146 (combine 145 (fun _ => line144) (fun _ => line145)) (combine 147 (fun _ => line146) (fun _ => line147))))
theorem box140_checked : certification 140 148 Atlas.band140 layout box140 = true := by native_decide
theorem box140_ok : Statistics 140 148 layout box140 :=
  certify (fun i hl hu => Atlas.band140_correct i (by omega) (by omega)) layout_ok box140_checked
#print axioms box140_ok
end L128.Bound23.Price.BankData
