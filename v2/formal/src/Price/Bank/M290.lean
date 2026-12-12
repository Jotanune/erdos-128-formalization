import Price.Location
import Price.Plates.H290
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line290 : Lines := momentData% "data/stats/M290.bin"
def line291 : Lines := momentData% "data/stats/M291.bin"
def line292 : Lines := momentData% "data/stats/M292.bin"
def box290 : Records := (combine 291 (fun _ => line290) (combine 292 (fun _ => line291) (fun _ => line292)))
theorem box290_checked : certification 290 293 Atlas.band290 layout box290 = true := by native_decide
theorem box290_ok : Statistics 290 293 layout box290 :=
  certify (fun i hl hu => Atlas.band290_correct i (by omega) (by omega)) layout_ok box290_checked
#print axioms box290_ok
end L128.Bound23.Price.BankData
