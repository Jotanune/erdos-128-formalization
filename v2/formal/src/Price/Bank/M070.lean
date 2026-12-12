import Price.Location
import Price.Plates.H070
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line070 : Lines := momentData% "data/stats/M070.bin"
def line071 : Lines := momentData% "data/stats/M071.bin"
def line072 : Lines := momentData% "data/stats/M072.bin"
def box070 : Records := (combine 71 (fun _ => line070) (combine 72 (fun _ => line071) (fun _ => line072)))
theorem box070_checked : certification 70 73 Atlas.band070 layout box070 = true := by native_decide
theorem box070_ok : Statistics 70 73 layout box070 :=
  certify (fun i hl hu => Atlas.band070_correct i (by omega) (by omega)) layout_ok box070_checked
#print axioms box070_ok
end L128.Bound23.Price.BankData
