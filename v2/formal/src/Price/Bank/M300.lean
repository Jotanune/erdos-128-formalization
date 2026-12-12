import Price.Location
import Price.Plates.H300
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line300 : Lines := momentData% "data/stats/M300.bin"
def line301 : Lines := momentData% "data/stats/M301.bin"
def line302 : Lines := momentData% "data/stats/M302.bin"
def line303 : Lines := momentData% "data/stats/M303.bin"
def box300 : Records := (combine 302 (combine 301 (fun _ => line300) (fun _ => line301)) (combine 303 (fun _ => line302) (fun _ => line303)))
theorem box300_checked : certification 300 304 Atlas.band300 layout box300 = true := by native_decide
theorem box300_ok : Statistics 300 304 layout box300 :=
  certify (fun i hl hu => Atlas.band300_correct i (by omega) (by omega)) layout_ok box300_checked
#print axioms box300_ok
end L128.Bound23.Price.BankData
