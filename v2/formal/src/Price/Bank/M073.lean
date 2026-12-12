import Price.Location
import Price.Plates.H070
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line073 : Lines := momentData% "data/stats/M073.bin"
def line074 : Lines := momentData% "data/stats/M074.bin"
def line075 : Lines := momentData% "data/stats/M075.bin"
def box073 : Records := (combine 74 (fun _ => line073) (combine 75 (fun _ => line074) (fun _ => line075)))
theorem box073_checked : certification 73 76 Atlas.band070 layout box073 = true := by native_decide
theorem box073_ok : Statistics 73 76 layout box073 :=
  certify (fun i hl hu => Atlas.band070_correct i (by omega) (by omega)) layout_ok box073_checked
#print axioms box073_ok
end L128.Bound23.Price.BankData
