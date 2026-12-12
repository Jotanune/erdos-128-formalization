import Price.Location
import Price.Plates.H310
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line318 : Lines := momentData% "data/stats/M318.bin"
def line319 : Lines := momentData% "data/stats/M319.bin"
def box318 : Records := (combine 319 (fun _ => line318) (fun _ => line319))
theorem box318_checked : certification 318 320 Atlas.band310 layout box318 = true := by native_decide
theorem box318_ok : Statistics 318 320 layout box318 :=
  certify (fun i hl hu => Atlas.band310_correct i (by omega) (by omega)) layout_ok box318_checked
#print axioms box318_ok
end L128.Bound23.Price.BankData
