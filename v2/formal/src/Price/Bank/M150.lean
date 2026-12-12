import Price.Location
import Price.Plates.H150
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line150 : Lines := momentData% "data/stats/M150.bin"
def line151 : Lines := momentData% "data/stats/M151.bin"
def line152 : Lines := momentData% "data/stats/M152.bin"
def line153 : Lines := momentData% "data/stats/M153.bin"
def line154 : Lines := momentData% "data/stats/M154.bin"
def line155 : Lines := momentData% "data/stats/M155.bin"
def line156 : Lines := momentData% "data/stats/M156.bin"
def line157 : Lines := momentData% "data/stats/M157.bin"
def line158 : Lines := momentData% "data/stats/M158.bin"
def line159 : Lines := momentData% "data/stats/M159.bin"
def box150 : Records := (combine 155 (combine 152 (combine 151 (fun _ => line150) (fun _ => line151)) (combine 153 (fun _ => line152) (combine 154 (fun _ => line153) (fun _ => line154)))) (combine 157 (combine 156 (fun _ => line155) (fun _ => line156)) (combine 158 (fun _ => line157) (combine 159 (fun _ => line158) (fun _ => line159)))))
theorem box150_checked : certification 150 160 Atlas.band150 layout box150 = true := by native_decide
theorem box150_ok : Statistics 150 160 layout box150 :=
  certify (fun i hl hu => Atlas.band150_correct i (by omega) (by omega)) layout_ok box150_checked
#print axioms box150_ok
end L128.Bound23.Price.BankData
