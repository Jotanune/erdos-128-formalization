import Price.Location
import Price.Plates.H040
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line040 : Lines := momentData% "data/stats/M040.bin"
def line041 : Lines := momentData% "data/stats/M041.bin"
def line042 : Lines := momentData% "data/stats/M042.bin"
def line043 : Lines := momentData% "data/stats/M043.bin"
def line044 : Lines := momentData% "data/stats/M044.bin"
def line045 : Lines := momentData% "data/stats/M045.bin"
def line046 : Lines := momentData% "data/stats/M046.bin"
def line047 : Lines := momentData% "data/stats/M047.bin"
def line048 : Lines := momentData% "data/stats/M048.bin"
def box040 : Records := (combine 44 (combine 42 (combine 41 (fun _ => line040) (fun _ => line041)) (combine 43 (fun _ => line042) (fun _ => line043))) (combine 46 (combine 45 (fun _ => line044) (fun _ => line045)) (combine 47 (fun _ => line046) (combine 48 (fun _ => line047) (fun _ => line048)))))
theorem box040_checked : certification 40 49 Atlas.band040 layout box040 = true := by native_decide
theorem box040_ok : Statistics 40 49 layout box040 :=
  certify (fun i hl hu => Atlas.band040_correct i (by omega) (by omega)) layout_ok box040_checked
#print axioms box040_ok
end L128.Bound23.Price.BankData
