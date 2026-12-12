import Price.Location
import Price.Plates.H070
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line076 : Lines := momentData% "data/stats/M076.bin"
def line077 : Lines := momentData% "data/stats/M077.bin"
def line078 : Lines := momentData% "data/stats/M078.bin"
def line079 : Lines := momentData% "data/stats/M079.bin"
def box076 : Records := (combine 78 (combine 77 (fun _ => line076) (fun _ => line077)) (combine 79 (fun _ => line078) (fun _ => line079)))
theorem box076_checked : certification 76 80 Atlas.band070 layout box076 = true := by native_decide
theorem box076_ok : Statistics 76 80 layout box076 :=
  certify (fun i hl hu => Atlas.band070_correct i (by omega) (by omega)) layout_ok box076_checked
#print axioms box076_ok
end L128.Bound23.Price.BankData
