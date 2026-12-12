import Price.Location
import Price.Plates.H030
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line030 : Lines := momentData% "data/stats/M030.bin"
def line031 : Lines := momentData% "data/stats/M031.bin"
def line032 : Lines := momentData% "data/stats/M032.bin"
def line033 : Lines := momentData% "data/stats/M033.bin"
def line034 : Lines := momentData% "data/stats/M034.bin"
def line035 : Lines := momentData% "data/stats/M035.bin"
def line036 : Lines := momentData% "data/stats/M036.bin"
def line037 : Lines := momentData% "data/stats/M037.bin"
def line038 : Lines := momentData% "data/stats/M038.bin"
def line039 : Lines := momentData% "data/stats/M039.bin"
def box030 : Records := (combine 35 (combine 32 (combine 31 (fun _ => line030) (fun _ => line031)) (combine 33 (fun _ => line032) (combine 34 (fun _ => line033) (fun _ => line034)))) (combine 37 (combine 36 (fun _ => line035) (fun _ => line036)) (combine 38 (fun _ => line037) (combine 39 (fun _ => line038) (fun _ => line039)))))
theorem box030_checked : certification 30 40 Atlas.band030 layout box030 = true := by native_decide
theorem box030_ok : Statistics 30 40 layout box030 :=
  certify (fun i hl hu => Atlas.band030_correct i (by omega) (by omega)) layout_ok box030_checked
#print axioms box030_ok
end L128.Bound23.Price.BankData
