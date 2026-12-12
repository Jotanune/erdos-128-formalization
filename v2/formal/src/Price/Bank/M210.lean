import Price.Location
import Price.Plates.H210
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line210 : Lines := momentData% "data/stats/M210.bin"
def line211 : Lines := momentData% "data/stats/M211.bin"
def line212 : Lines := momentData% "data/stats/M212.bin"
def line213 : Lines := momentData% "data/stats/M213.bin"
def box210 : Records := (combine 212 (combine 211 (fun _ => line210) (fun _ => line211)) (combine 213 (fun _ => line212) (fun _ => line213)))
theorem box210_checked : certification 210 214 Atlas.band210 layout box210 = true := by native_decide
theorem box210_ok : Statistics 210 214 layout box210 :=
  certify (fun i hl hu => Atlas.band210_correct i (by omega) (by omega)) layout_ok box210_checked
#print axioms box210_ok
end L128.Bound23.Price.BankData
