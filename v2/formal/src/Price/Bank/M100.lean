import Price.Location
import Price.Plates.H100
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line100 : Lines := momentData% "data/stats/M100.bin"
def line101 : Lines := momentData% "data/stats/M101.bin"
def line102 : Lines := momentData% "data/stats/M102.bin"
def line103 : Lines := momentData% "data/stats/M103.bin"
def line104 : Lines := momentData% "data/stats/M104.bin"
def line105 : Lines := momentData% "data/stats/M105.bin"
def line106 : Lines := momentData% "data/stats/M106.bin"
def line107 : Lines := momentData% "data/stats/M107.bin"
def line108 : Lines := momentData% "data/stats/M108.bin"
def line109 : Lines := momentData% "data/stats/M109.bin"
def box100 : Records := (combine 105 (combine 102 (combine 101 (fun _ => line100) (fun _ => line101)) (combine 103 (fun _ => line102) (combine 104 (fun _ => line103) (fun _ => line104)))) (combine 107 (combine 106 (fun _ => line105) (fun _ => line106)) (combine 108 (fun _ => line107) (combine 109 (fun _ => line108) (fun _ => line109)))))
theorem box100_checked : certification 100 110 Atlas.band100 layout box100 = true := by native_decide
theorem box100_ok : Statistics 100 110 layout box100 :=
  certify (fun i hl hu => Atlas.band100_correct i (by omega) (by omega)) layout_ok box100_checked
#print axioms box100_ok
end L128.Bound23.Price.BankData
