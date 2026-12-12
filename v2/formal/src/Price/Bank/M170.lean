import Price.Location
import Price.Plates.H170
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line170 : Lines := momentData% "data/stats/M170.bin"
def line171 : Lines := momentData% "data/stats/M171.bin"
def line172 : Lines := momentData% "data/stats/M172.bin"
def line173 : Lines := momentData% "data/stats/M173.bin"
def line174 : Lines := momentData% "data/stats/M174.bin"
def line175 : Lines := momentData% "data/stats/M175.bin"
def line176 : Lines := momentData% "data/stats/M176.bin"
def line177 : Lines := momentData% "data/stats/M177.bin"
def line178 : Lines := momentData% "data/stats/M178.bin"
def line179 : Lines := momentData% "data/stats/M179.bin"
def box170 : Records := (combine 175 (combine 172 (combine 171 (fun _ => line170) (fun _ => line171)) (combine 173 (fun _ => line172) (combine 174 (fun _ => line173) (fun _ => line174)))) (combine 177 (combine 176 (fun _ => line175) (fun _ => line176)) (combine 178 (fun _ => line177) (combine 179 (fun _ => line178) (fun _ => line179)))))
theorem box170_checked : certification 170 180 Atlas.band170 layout box170 = true := by native_decide
theorem box170_ok : Statistics 170 180 layout box170 :=
  certify (fun i hl hu => Atlas.band170_correct i (by omega) (by omega)) layout_ok box170_checked
#print axioms box170_ok
end L128.Bound23.Price.BankData
