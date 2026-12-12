import Price.Location
import Price.Plates.H060
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line060 : Lines := momentData% "data/stats/M060.bin"
def line061 : Lines := momentData% "data/stats/M061.bin"
def line062 : Lines := momentData% "data/stats/M062.bin"
def line063 : Lines := momentData% "data/stats/M063.bin"
def line064 : Lines := momentData% "data/stats/M064.bin"
def line065 : Lines := momentData% "data/stats/M065.bin"
def line066 : Lines := momentData% "data/stats/M066.bin"
def box060 : Records := (combine 63 (combine 61 (fun _ => line060) (combine 62 (fun _ => line061) (fun _ => line062))) (combine 65 (combine 64 (fun _ => line063) (fun _ => line064)) (combine 66 (fun _ => line065) (fun _ => line066))))
theorem box060_checked : certification 60 67 Atlas.band060 layout box060 = true := by native_decide
theorem box060_ok : Statistics 60 67 layout box060 :=
  certify (fun i hl hu => Atlas.band060_correct i (by omega) (by omega)) layout_ok box060_checked
#print axioms box060_ok
end L128.Bound23.Price.BankData
