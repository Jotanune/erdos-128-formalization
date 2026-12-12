import Price.Location
import Price.Plates.H020
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line020 : Lines := momentData% "data/stats/M020.bin"
def line021 : Lines := momentData% "data/stats/M021.bin"
def line022 : Lines := momentData% "data/stats/M022.bin"
def line023 : Lines := momentData% "data/stats/M023.bin"
def line024 : Lines := momentData% "data/stats/M024.bin"
def line025 : Lines := momentData% "data/stats/M025.bin"
def line026 : Lines := momentData% "data/stats/M026.bin"
def line027 : Lines := momentData% "data/stats/M027.bin"
def line028 : Lines := momentData% "data/stats/M028.bin"
def line029 : Lines := momentData% "data/stats/M029.bin"
def box020 : Records := (combine 25 (combine 22 (combine 21 (fun _ => line020) (fun _ => line021)) (combine 23 (fun _ => line022) (combine 24 (fun _ => line023) (fun _ => line024)))) (combine 27 (combine 26 (fun _ => line025) (fun _ => line026)) (combine 28 (fun _ => line027) (combine 29 (fun _ => line028) (fun _ => line029)))))
theorem box020_checked : certification 20 30 Atlas.band020 layout box020 = true := by native_decide
theorem box020_ok : Statistics 20 30 layout box020 :=
  certify (fun i hl hu => Atlas.band020_correct i (by omega) (by omega)) layout_ok box020_checked
#print axioms box020_ok
end L128.Bound23.Price.BankData
