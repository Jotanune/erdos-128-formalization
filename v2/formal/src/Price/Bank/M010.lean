import Price.Location
import Price.Plates.H010
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line010 : Lines := momentData% "data/stats/M010.bin"
def line011 : Lines := momentData% "data/stats/M011.bin"
def line012 : Lines := momentData% "data/stats/M012.bin"
def line013 : Lines := momentData% "data/stats/M013.bin"
def line014 : Lines := momentData% "data/stats/M014.bin"
def line015 : Lines := momentData% "data/stats/M015.bin"
def line016 : Lines := momentData% "data/stats/M016.bin"
def line017 : Lines := momentData% "data/stats/M017.bin"
def line018 : Lines := momentData% "data/stats/M018.bin"
def line019 : Lines := momentData% "data/stats/M019.bin"
def box010 : Records := (combine 15 (combine 12 (combine 11 (fun _ => line010) (fun _ => line011)) (combine 13 (fun _ => line012) (combine 14 (fun _ => line013) (fun _ => line014)))) (combine 17 (combine 16 (fun _ => line015) (fun _ => line016)) (combine 18 (fun _ => line017) (combine 19 (fun _ => line018) (fun _ => line019)))))
theorem box010_checked : certification 10 20 Atlas.band010 layout box010 = true := by native_decide
theorem box010_ok : Statistics 10 20 layout box010 :=
  certify (fun i hl hu => Atlas.band010_correct i (by omega) (by omega)) layout_ok box010_checked
#print axioms box010_ok
end L128.Bound23.Price.BankData
