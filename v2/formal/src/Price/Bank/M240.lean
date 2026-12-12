import Price.Location
import Price.Plates.H240
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line240 : Lines := momentData% "data/stats/M240.bin"
def line241 : Lines := momentData% "data/stats/M241.bin"
def line242 : Lines := momentData% "data/stats/M242.bin"
def box240 : Records := (combine 241 (fun _ => line240) (combine 242 (fun _ => line241) (fun _ => line242)))
theorem box240_checked : certification 240 243 Atlas.band240 layout box240 = true := by native_decide
theorem box240_ok : Statistics 240 243 layout box240 :=
  certify (fun i hl hu => Atlas.band240_correct i (by omega) (by omega)) layout_ok box240_checked
#print axioms box240_ok
end L128.Bound23.Price.BankData
