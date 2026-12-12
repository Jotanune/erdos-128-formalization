import Price.Location
import Price.Plates.H400
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line400 : Lines := momentData% "data/stats/M400.bin"
def line401 : Lines := momentData% "data/stats/M401.bin"
def line402 : Lines := momentData% "data/stats/M402.bin"
def line403 : Lines := momentData% "data/stats/M403.bin"
def line404 : Lines := momentData% "data/stats/M404.bin"
def line405 : Lines := momentData% "data/stats/M405.bin"
def line406 : Lines := momentData% "data/stats/M406.bin"
def line407 : Lines := momentData% "data/stats/M407.bin"
def line408 : Lines := momentData% "data/stats/M408.bin"
def line409 : Lines := momentData% "data/stats/M409.bin"
def box400 : Records := (combine 405 (combine 402 (combine 401 (fun _ => line400) (fun _ => line401)) (combine 403 (fun _ => line402) (combine 404 (fun _ => line403) (fun _ => line404)))) (combine 407 (combine 406 (fun _ => line405) (fun _ => line406)) (combine 408 (fun _ => line407) (combine 409 (fun _ => line408) (fun _ => line409)))))
theorem box400_checked : certification 400 410 Atlas.band400 layout box400 = true := by native_decide
theorem box400_ok : Statistics 400 410 layout box400 :=
  certify (fun i hl hu => Atlas.band400_correct i (by omega) (by omega)) layout_ok box400_checked
#print axioms box400_ok
end L128.Bound23.Price.BankData
