import Price.Location
import Price.Plates.H270
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line274 : Lines := momentData% "data/stats/M274.bin"
def line275 : Lines := momentData% "data/stats/M275.bin"
def line276 : Lines := momentData% "data/stats/M276.bin"
def box274 : Records := (combine 275 (fun _ => line274) (combine 276 (fun _ => line275) (fun _ => line276)))
theorem box274_checked : certification 274 277 Atlas.band270 layout box274 = true := by native_decide
theorem box274_ok : Statistics 274 277 layout box274 :=
  certify (fun i hl hu => Atlas.band270_correct i (by omega) (by omega)) layout_ok box274_checked
#print axioms box274_ok
end L128.Bound23.Price.BankData
