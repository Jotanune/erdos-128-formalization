import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray300 : Tray := atlasData% "data/trays/H300.bin"
def tray301 : Tray := atlasData% "data/trays/H301.bin"
def tray302 : Tray := atlasData% "data/trays/H302.bin"
def tray303 : Tray := atlasData% "data/trays/H303.bin"
def tray304 : Tray := atlasData% "data/trays/H304.bin"
def tray305 : Tray := atlasData% "data/trays/H305.bin"
def tray306 : Tray := atlasData% "data/trays/H306.bin"
def tray307 : Tray := atlasData% "data/trays/H307.bin"
def tray308 : Tray := atlasData% "data/trays/H308.bin"
def tray309 : Tray := atlasData% "data/trays/H309.bin"
def band300 : Sheet := (combine 305 (combine 302 (combine 301 (fun _ => tray300) (fun _ => tray301)) (combine 303 (fun _ => tray302) (combine 304 (fun _ => tray303) (fun _ => tray304)))) (combine 307 (combine 306 (fun _ => tray305) (fun _ => tray306)) (combine 308 (fun _ => tray307) (combine 309 (fun _ => tray308) (fun _ => tray309)))))
theorem band300_correct : Proof 300 310 band300 := confirm (by native_decide)
#print axioms band300_correct
end L128.Bound23.Price.Atlas
