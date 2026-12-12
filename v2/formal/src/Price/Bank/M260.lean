import Price.Location
import Price.Plates.H260
namespace L128.Bound23.Price.BankData
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def line260 : Lines := momentData% "data/stats/M260.bin"
def line261 : Lines := momentData% "data/stats/M261.bin"
def line262 : Lines := momentData% "data/stats/M262.bin"
def line263 : Lines := momentData% "data/stats/M263.bin"
def line264 : Lines := momentData% "data/stats/M264.bin"
def box260 : Records := (combine 262 (combine 261 (fun _ => line260) (fun _ => line261)) (combine 263 (fun _ => line262) (combine 264 (fun _ => line263) (fun _ => line264))))
theorem box260_checked : certification 260 265 Atlas.band260 layout box260 = true := by native_decide
theorem box260_ok : Statistics 260 265 layout box260 :=
  certify (fun i hl hu => Atlas.band260_correct i (by omega) (by omega)) layout_ok box260_checked
#print axioms box260_ok
end L128.Bound23.Price.BankData
