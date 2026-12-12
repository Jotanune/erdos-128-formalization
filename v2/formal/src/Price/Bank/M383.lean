import Price.Location
import Price.Plates.H380
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line383 : Lines := momentData% "data/stats/M383.bin"
def line384 : Lines := momentData% "data/stats/M384.bin"
def line385 : Lines := momentData% "data/stats/M385.bin"
def line386 : Lines := momentData% "data/stats/M386.bin"
def line387 : Lines := momentData% "data/stats/M387.bin"
def line388 : Lines := momentData% "data/stats/M388.bin"
def line389 : Lines := momentData% "data/stats/M389.bin"
def box383 : Records := (combine 386 (combine 384 (fun _ => line383) (combine 385 (fun _ => line384) (fun _ => line385))) (combine 388 (combine 387 (fun _ => line386) (fun _ => line387)) (combine 389 (fun _ => line388) (fun _ => line389))))
theorem box383_checked : certification 383 390 Atlas.band380 layout box383 = true := by native_decide
theorem box383_ok : Statistics 383 390 layout box383 :=
  certify (fun i hl hu => Atlas.band380_correct i (by omega) (by omega)) layout_ok box383_checked
#print axioms box383_ok
end L128.Bound23.Price.BankData
