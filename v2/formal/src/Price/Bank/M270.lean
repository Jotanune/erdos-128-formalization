import Price.Location
import Price.Plates.H270
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line270 : Lines := momentData% "data/stats/M270.bin"
def line271 : Lines := momentData% "data/stats/M271.bin"
def line272 : Lines := momentData% "data/stats/M272.bin"
def line273 : Lines := momentData% "data/stats/M273.bin"
def box270 : Records := (combine 272 (combine 271 (fun _ => line270) (fun _ => line271)) (combine 273 (fun _ => line272) (fun _ => line273)))
theorem box270_checked : certification 270 274 Atlas.band270 layout box270 = true := by native_decide
theorem box270_ok : Statistics 270 274 layout box270 :=
  certify (fun i hl hu => Atlas.band270_correct i (by omega) (by omega)) layout_ok box270_checked
#print axioms box270_ok
end L128.Bound23.Price.BankData
