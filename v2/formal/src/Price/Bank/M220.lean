import Price.Location
import Price.Plates.H220
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line220 : Lines := momentData% "data/stats/M220.bin"
def line221 : Lines := momentData% "data/stats/M221.bin"
def line222 : Lines := momentData% "data/stats/M222.bin"
def line223 : Lines := momentData% "data/stats/M223.bin"
def line224 : Lines := momentData% "data/stats/M224.bin"
def line225 : Lines := momentData% "data/stats/M225.bin"
def line226 : Lines := momentData% "data/stats/M226.bin"
def line227 : Lines := momentData% "data/stats/M227.bin"
def line228 : Lines := momentData% "data/stats/M228.bin"
def line229 : Lines := momentData% "data/stats/M229.bin"
def box220 : Records := (combine 225 (combine 222 (combine 221 (fun _ => line220) (fun _ => line221)) (combine 223 (fun _ => line222) (combine 224 (fun _ => line223) (fun _ => line224)))) (combine 227 (combine 226 (fun _ => line225) (fun _ => line226)) (combine 228 (fun _ => line227) (combine 229 (fun _ => line228) (fun _ => line229)))))
theorem box220_checked : certification 220 230 Atlas.band220 layout box220 = true := by native_decide
theorem box220_ok : Statistics 220 230 layout box220 :=
  certify (fun i hl hu => Atlas.band220_correct i (by omega) (by omega)) layout_ok box220_checked
#print axioms box220_ok
end L128.Bound23.Price.BankData
