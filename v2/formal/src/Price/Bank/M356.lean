import Price.Location
import Price.Plates.H350
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line356 : Lines := momentData% "data/stats/M356.bin"
def line357 : Lines := momentData% "data/stats/M357.bin"
def line358 : Lines := momentData% "data/stats/M358.bin"
def line359 : Lines := momentData% "data/stats/M359.bin"
def box356 : Records := (combine 358 (combine 357 (fun _ => line356) (fun _ => line357)) (combine 359 (fun _ => line358) (fun _ => line359)))
theorem box356_checked : certification 356 360 Atlas.band350 layout box356 = true := by native_decide
theorem box356_ok : Statistics 356 360 layout box356 :=
  certify (fun i hl hu => Atlas.band350_correct i (by omega) (by omega)) layout_ok box356_checked
#print axioms box356_ok
end L128.Bound23.Price.BankData
