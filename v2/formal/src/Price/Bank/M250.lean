import Price.Location
import Price.Plates.H250
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line250 : Lines := momentData% "data/stats/M250.bin"
def line251 : Lines := momentData% "data/stats/M251.bin"
def line252 : Lines := momentData% "data/stats/M252.bin"
def line253 : Lines := momentData% "data/stats/M253.bin"
def line254 : Lines := momentData% "data/stats/M254.bin"
def line255 : Lines := momentData% "data/stats/M255.bin"
def box250 : Records := (combine 253 (combine 251 (fun _ => line250) (combine 252 (fun _ => line251) (fun _ => line252))) (combine 254 (fun _ => line253) (combine 255 (fun _ => line254) (fun _ => line255))))
theorem box250_checked : certification 250 256 Atlas.band250 layout box250 = true := by native_decide
theorem box250_ok : Statistics 250 256 layout box250 :=
  certify (fun i hl hu => Atlas.band250_correct i (by omega) (by omega)) layout_ok box250_checked
#print axioms box250_ok
end L128.Bound23.Price.BankData
