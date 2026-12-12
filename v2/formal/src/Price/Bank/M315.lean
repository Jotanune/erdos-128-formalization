import Price.Location
import Price.Plates.H310
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line315 : Lines := momentData% "data/stats/M315.bin"
def line316 : Lines := momentData% "data/stats/M316.bin"
def line317 : Lines := momentData% "data/stats/M317.bin"
def box315 : Records := (combine 316 (fun _ => line315) (combine 317 (fun _ => line316) (fun _ => line317)))
theorem box315_checked : certification 315 318 Atlas.band310 layout box315 = true := by native_decide
theorem box315_ok : Statistics 315 318 layout box315 :=
  certify (fun i hl hu => Atlas.band310_correct i (by omega) (by omega)) layout_ok box315_checked
#print axioms box315_ok
end L128.Bound23.Price.BankData
