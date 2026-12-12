import Price.Location
import Price.Plates.H190
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line190 : Lines := momentData% "data/stats/M190.bin"
def line191 : Lines := momentData% "data/stats/M191.bin"
def line192 : Lines := momentData% "data/stats/M192.bin"
def line193 : Lines := momentData% "data/stats/M193.bin"
def line194 : Lines := momentData% "data/stats/M194.bin"
def line195 : Lines := momentData% "data/stats/M195.bin"
def line196 : Lines := momentData% "data/stats/M196.bin"
def line197 : Lines := momentData% "data/stats/M197.bin"
def line198 : Lines := momentData% "data/stats/M198.bin"
def line199 : Lines := momentData% "data/stats/M199.bin"
def box190 : Records := (combine 195 (combine 192 (combine 191 (fun _ => line190) (fun _ => line191)) (combine 193 (fun _ => line192) (combine 194 (fun _ => line193) (fun _ => line194)))) (combine 197 (combine 196 (fun _ => line195) (fun _ => line196)) (combine 198 (fun _ => line197) (combine 199 (fun _ => line198) (fun _ => line199)))))
theorem box190_checked : certification 190 200 Atlas.band190 layout box190 = true := by native_decide
theorem box190_ok : Statistics 190 200 layout box190 :=
  certify (fun i hl hu => Atlas.band190_correct i (by omega) (by omega)) layout_ok box190_checked
#print axioms box190_ok
end L128.Bound23.Price.BankData
