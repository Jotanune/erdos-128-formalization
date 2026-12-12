import Price.Location
import Price.Plates.H110
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line110 : Lines := momentData% "data/stats/M110.bin"
def line111 : Lines := momentData% "data/stats/M111.bin"
def line112 : Lines := momentData% "data/stats/M112.bin"
def line113 : Lines := momentData% "data/stats/M113.bin"
def line114 : Lines := momentData% "data/stats/M114.bin"
def line115 : Lines := momentData% "data/stats/M115.bin"
def line116 : Lines := momentData% "data/stats/M116.bin"
def box110 : Records := (combine 113 (combine 111 (fun _ => line110) (combine 112 (fun _ => line111) (fun _ => line112))) (combine 115 (combine 114 (fun _ => line113) (fun _ => line114)) (combine 116 (fun _ => line115) (fun _ => line116))))
theorem box110_checked : certification 110 117 Atlas.band110 layout box110 = true := by native_decide
theorem box110_ok : Statistics 110 117 layout box110 :=
  certify (fun i hl hu => Atlas.band110_correct i (by omega) (by omega)) layout_ok box110_checked
#print axioms box110_ok
end L128.Bound23.Price.BankData
