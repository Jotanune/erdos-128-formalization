import Price.Location
import Price.Plates.H120
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line124 : Lines := momentData% "data/stats/M124.bin"
def line125 : Lines := momentData% "data/stats/M125.bin"
def line126 : Lines := momentData% "data/stats/M126.bin"
def line127 : Lines := momentData% "data/stats/M127.bin"
def box124 : Records := (combine 126 (combine 125 (fun _ => line124) (fun _ => line125)) (combine 127 (fun _ => line126) (fun _ => line127)))
theorem box124_checked : certification 124 128 Atlas.band120 layout box124 = true := by native_decide
theorem box124_ok : Statistics 124 128 layout box124 :=
  certify (fun i hl hu => Atlas.band120_correct i (by omega) (by omega)) layout_ok box124_checked
#print axioms box124_ok
end L128.Bound23.Price.BankData
