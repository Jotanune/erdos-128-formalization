import Price.Location
import Price.Plates.H000
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line000 : Lines := momentData% "data/stats/M000.bin"
def line001 : Lines := momentData% "data/stats/M001.bin"
def line002 : Lines := momentData% "data/stats/M002.bin"
def line003 : Lines := momentData% "data/stats/M003.bin"
def line004 : Lines := momentData% "data/stats/M004.bin"
def line005 : Lines := momentData% "data/stats/M005.bin"
def line006 : Lines := momentData% "data/stats/M006.bin"
def line007 : Lines := momentData% "data/stats/M007.bin"
def line008 : Lines := momentData% "data/stats/M008.bin"
def line009 : Lines := momentData% "data/stats/M009.bin"
def box000 : Records := (combine 5 (combine 2 (combine 1 (fun _ => line000) (fun _ => line001)) (combine 3 (fun _ => line002) (combine 4 (fun _ => line003) (fun _ => line004)))) (combine 7 (combine 6 (fun _ => line005) (fun _ => line006)) (combine 8 (fun _ => line007) (combine 9 (fun _ => line008) (fun _ => line009)))))
theorem box000_checked : certification 0 10 Atlas.band000 layout box000 = true := by native_decide
theorem box000_ok : Statistics 0 10 layout box000 :=
  certify (fun i hl hu => Atlas.band000_correct i (by omega) (by omega)) layout_ok box000_checked
#print axioms box000_ok
end L128.Bound23.Price.BankData
