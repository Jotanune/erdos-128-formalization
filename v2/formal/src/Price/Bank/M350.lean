import Price.Location
import Price.Plates.H350
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line350 : Lines := momentData% "data/stats/M350.bin"
def line351 : Lines := momentData% "data/stats/M351.bin"
def line352 : Lines := momentData% "data/stats/M352.bin"
def line353 : Lines := momentData% "data/stats/M353.bin"
def line354 : Lines := momentData% "data/stats/M354.bin"
def line355 : Lines := momentData% "data/stats/M355.bin"
def box350 : Records := (combine 353 (combine 351 (fun _ => line350) (combine 352 (fun _ => line351) (fun _ => line352))) (combine 354 (fun _ => line353) (combine 355 (fun _ => line354) (fun _ => line355))))
theorem box350_checked : certification 350 356 Atlas.band350 layout box350 = true := by native_decide
theorem box350_ok : Statistics 350 356 layout box350 :=
  certify (fun i hl hu => Atlas.band350_correct i (by omega) (by omega)) layout_ok box350_checked
#print axioms box350_ok
end L128.Bound23.Price.BankData
