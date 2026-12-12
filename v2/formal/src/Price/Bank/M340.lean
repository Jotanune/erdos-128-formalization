import Price.Location
import Price.Plates.H340
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line340 : Lines := momentData% "data/stats/M340.bin"
def line341 : Lines := momentData% "data/stats/M341.bin"
def line342 : Lines := momentData% "data/stats/M342.bin"
def line343 : Lines := momentData% "data/stats/M343.bin"
def line344 : Lines := momentData% "data/stats/M344.bin"
def line345 : Lines := momentData% "data/stats/M345.bin"
def box340 : Records := (combine 343 (combine 341 (fun _ => line340) (combine 342 (fun _ => line341) (fun _ => line342))) (combine 344 (fun _ => line343) (combine 345 (fun _ => line344) (fun _ => line345))))
theorem box340_checked : certification 340 346 Atlas.band340 layout box340 = true := by native_decide
theorem box340_ok : Statistics 340 346 layout box340 :=
  certify (fun i hl hu => Atlas.band340_correct i (by omega) (by omega)) layout_ok box340_checked
#print axioms box340_ok
end L128.Bound23.Price.BankData
