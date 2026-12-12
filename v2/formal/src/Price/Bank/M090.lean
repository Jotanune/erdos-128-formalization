import Price.Location
import Price.Plates.H090
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line090 : Lines := momentData% "data/stats/M090.bin"
def line091 : Lines := momentData% "data/stats/M091.bin"
def line092 : Lines := momentData% "data/stats/M092.bin"
def line093 : Lines := momentData% "data/stats/M093.bin"
def line094 : Lines := momentData% "data/stats/M094.bin"
def line095 : Lines := momentData% "data/stats/M095.bin"
def line096 : Lines := momentData% "data/stats/M096.bin"
def line097 : Lines := momentData% "data/stats/M097.bin"
def line098 : Lines := momentData% "data/stats/M098.bin"
def line099 : Lines := momentData% "data/stats/M099.bin"
def box090 : Records := (combine 95 (combine 92 (combine 91 (fun _ => line090) (fun _ => line091)) (combine 93 (fun _ => line092) (combine 94 (fun _ => line093) (fun _ => line094)))) (combine 97 (combine 96 (fun _ => line095) (fun _ => line096)) (combine 98 (fun _ => line097) (combine 99 (fun _ => line098) (fun _ => line099)))))
theorem box090_checked : certification 90 100 Atlas.band090 layout box090 = true := by native_decide
theorem box090_ok : Statistics 90 100 layout box090 :=
  certify (fun i hl hu => Atlas.band090_correct i (by omega) (by omega)) layout_ok box090_checked
#print axioms box090_ok
end L128.Bound23.Price.BankData
