import Price.Location
import Price.Plates.H200
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line200 : Lines := momentData% "data/stats/M200.bin"
def line201 : Lines := momentData% "data/stats/M201.bin"
def line202 : Lines := momentData% "data/stats/M202.bin"
def line203 : Lines := momentData% "data/stats/M203.bin"
def line204 : Lines := momentData% "data/stats/M204.bin"
def line205 : Lines := momentData% "data/stats/M205.bin"
def line206 : Lines := momentData% "data/stats/M206.bin"
def box200 : Records := (combine 203 (combine 201 (fun _ => line200) (combine 202 (fun _ => line201) (fun _ => line202))) (combine 205 (combine 204 (fun _ => line203) (fun _ => line204)) (combine 206 (fun _ => line205) (fun _ => line206))))
theorem box200_checked : certification 200 207 Atlas.band200 layout box200 = true := by native_decide
theorem box200_ok : Statistics 200 207 layout box200 :=
  certify (fun i hl hu => Atlas.band200_correct i (by omega) (by omega)) layout_ok box200_checked
#print axioms box200_ok
end L128.Bound23.Price.BankData
