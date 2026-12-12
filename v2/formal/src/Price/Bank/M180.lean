import Price.Location
import Price.Plates.H180
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line180 : Lines := momentData% "data/stats/M180.bin"
def line181 : Lines := momentData% "data/stats/M181.bin"
def line182 : Lines := momentData% "data/stats/M182.bin"
def line183 : Lines := momentData% "data/stats/M183.bin"
def line184 : Lines := momentData% "data/stats/M184.bin"
def line185 : Lines := momentData% "data/stats/M185.bin"
def line186 : Lines := momentData% "data/stats/M186.bin"
def line187 : Lines := momentData% "data/stats/M187.bin"
def line188 : Lines := momentData% "data/stats/M188.bin"
def line189 : Lines := momentData% "data/stats/M189.bin"
def box180 : Records := (combine 185 (combine 182 (combine 181 (fun _ => line180) (fun _ => line181)) (combine 183 (fun _ => line182) (combine 184 (fun _ => line183) (fun _ => line184)))) (combine 187 (combine 186 (fun _ => line185) (fun _ => line186)) (combine 188 (fun _ => line187) (combine 189 (fun _ => line188) (fun _ => line189)))))
theorem box180_checked : certification 180 190 Atlas.band180 layout box180 = true := by native_decide
theorem box180_ok : Statistics 180 190 layout box180 :=
  certify (fun i hl hu => Atlas.band180_correct i (by omega) (by omega)) layout_ok box180_checked
#print axioms box180_ok
end L128.Bound23.Price.BankData
