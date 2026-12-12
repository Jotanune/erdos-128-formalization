import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray230 : Tray := atlasData% "data/trays/H230.bin"
def tray231 : Tray := atlasData% "data/trays/H231.bin"
def tray232 : Tray := atlasData% "data/trays/H232.bin"
def tray233 : Tray := atlasData% "data/trays/H233.bin"
def tray234 : Tray := atlasData% "data/trays/H234.bin"
def tray235 : Tray := atlasData% "data/trays/H235.bin"
def tray236 : Tray := atlasData% "data/trays/H236.bin"
def tray237 : Tray := atlasData% "data/trays/H237.bin"
def tray238 : Tray := atlasData% "data/trays/H238.bin"
def tray239 : Tray := atlasData% "data/trays/H239.bin"
def band230 : Sheet := (combine 235 (combine 232 (combine 231 (fun _ => tray230) (fun _ => tray231)) (combine 233 (fun _ => tray232) (combine 234 (fun _ => tray233) (fun _ => tray234)))) (combine 237 (combine 236 (fun _ => tray235) (fun _ => tray236)) (combine 238 (fun _ => tray237) (combine 239 (fun _ => tray238) (fun _ => tray239)))))
theorem band230_correct : Proof 230 240 band230 := confirm (by native_decide)
#print axioms band230_correct
end L128.Bound23.Price.Atlas
