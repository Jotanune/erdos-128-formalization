import Price.Location
import Price.Plates.H210
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line214 : Lines := momentData% "data/stats/M214.bin"
def line215 : Lines := momentData% "data/stats/M215.bin"
def line216 : Lines := momentData% "data/stats/M216.bin"
def line217 : Lines := momentData% "data/stats/M217.bin"
def line218 : Lines := momentData% "data/stats/M218.bin"
def line219 : Lines := momentData% "data/stats/M219.bin"
def box214 : Records := (combine 217 (combine 215 (fun _ => line214) (combine 216 (fun _ => line215) (fun _ => line216))) (combine 218 (fun _ => line217) (combine 219 (fun _ => line218) (fun _ => line219))))
theorem box214_checked : certification 214 220 Atlas.band210 layout box214 = true := by native_decide
theorem box214_ok : Statistics 214 220 layout box214 :=
  certify (fun i hl hu => Atlas.band210_correct i (by omega) (by omega)) layout_ok box214_checked
#print axioms box214_ok
end L128.Bound23.Price.BankData
