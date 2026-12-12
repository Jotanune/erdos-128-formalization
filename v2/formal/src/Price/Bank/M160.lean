import Price.Location
import Price.Plates.H160
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line160 : Lines := momentData% "data/stats/M160.bin"
def line161 : Lines := momentData% "data/stats/M161.bin"
def line162 : Lines := momentData% "data/stats/M162.bin"
def line163 : Lines := momentData% "data/stats/M163.bin"
def line164 : Lines := momentData% "data/stats/M164.bin"
def line165 : Lines := momentData% "data/stats/M165.bin"
def box160 : Records := (combine 163 (combine 161 (fun _ => line160) (combine 162 (fun _ => line161) (fun _ => line162))) (combine 164 (fun _ => line163) (combine 165 (fun _ => line164) (fun _ => line165))))
theorem box160_checked : certification 160 166 Atlas.band160 layout box160 = true := by native_decide
theorem box160_ok : Statistics 160 166 layout box160 :=
  certify (fun i hl hu => Atlas.band160_correct i (by omega) (by omega)) layout_ok box160_checked
#print axioms box160_ok
end L128.Bound23.Price.BankData
