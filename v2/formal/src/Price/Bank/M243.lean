import Price.Location
import Price.Plates.H240
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line243 : Lines := momentData% "data/stats/M243.bin"
def line244 : Lines := momentData% "data/stats/M244.bin"
def line245 : Lines := momentData% "data/stats/M245.bin"
def box243 : Records := (combine 244 (fun _ => line243) (combine 245 (fun _ => line244) (fun _ => line245)))
theorem box243_checked : certification 243 246 Atlas.band240 layout box243 = true := by native_decide
theorem box243_ok : Statistics 243 246 layout box243 :=
  certify (fun i hl hu => Atlas.band240_correct i (by omega) (by omega)) layout_ok box243_checked
#print axioms box243_ok
end L128.Bound23.Price.BankData
