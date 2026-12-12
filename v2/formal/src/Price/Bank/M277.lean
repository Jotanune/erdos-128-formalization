import Price.Location
import Price.Plates.H270
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line277 : Lines := momentData% "data/stats/M277.bin"
def line278 : Lines := momentData% "data/stats/M278.bin"
def line279 : Lines := momentData% "data/stats/M279.bin"
def box277 : Records := (combine 278 (fun _ => line277) (combine 279 (fun _ => line278) (fun _ => line279)))
theorem box277_checked : certification 277 280 Atlas.band270 layout box277 = true := by native_decide
theorem box277_ok : Statistics 277 280 layout box277 :=
  certify (fun i hl hu => Atlas.band270_correct i (by omega) (by omega)) layout_ok box277_checked
#print axioms box277_ok
end L128.Bound23.Price.BankData
