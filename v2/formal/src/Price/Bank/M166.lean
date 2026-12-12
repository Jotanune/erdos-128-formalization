import Price.Location
import Price.Plates.H160
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line166 : Lines := momentData% "data/stats/M166.bin"
def line167 : Lines := momentData% "data/stats/M167.bin"
def line168 : Lines := momentData% "data/stats/M168.bin"
def line169 : Lines := momentData% "data/stats/M169.bin"
def box166 : Records := (combine 168 (combine 167 (fun _ => line166) (fun _ => line167)) (combine 169 (fun _ => line168) (fun _ => line169)))
theorem box166_checked : certification 166 170 Atlas.band160 layout box166 = true := by native_decide
theorem box166_ok : Statistics 166 170 layout box166 :=
  certify (fun i hl hu => Atlas.band160_correct i (by omega) (by omega)) layout_ok box166_checked
#print axioms box166_ok
end L128.Bound23.Price.BankData
