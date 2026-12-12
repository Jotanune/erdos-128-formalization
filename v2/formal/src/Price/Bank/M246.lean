import Price.Location
import Price.Plates.H240
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line246 : Lines := momentData% "data/stats/M246.bin"
def line247 : Lines := momentData% "data/stats/M247.bin"
def line248 : Lines := momentData% "data/stats/M248.bin"
def line249 : Lines := momentData% "data/stats/M249.bin"
def box246 : Records := (combine 248 (combine 247 (fun _ => line246) (fun _ => line247)) (combine 249 (fun _ => line248) (fun _ => line249)))
theorem box246_checked : certification 246 250 Atlas.band240 layout box246 = true := by native_decide
theorem box246_ok : Statistics 246 250 layout box246 :=
  certify (fun i hl hu => Atlas.band240_correct i (by omega) (by omega)) layout_ok box246_checked
#print axioms box246_ok
end L128.Bound23.Price.BankData
