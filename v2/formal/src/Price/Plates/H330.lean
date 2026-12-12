import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray330 : Tray := atlasData% "data/trays/H330.bin"
def tray331 : Tray := atlasData% "data/trays/H331.bin"
def tray332 : Tray := atlasData% "data/trays/H332.bin"
def tray333 : Tray := atlasData% "data/trays/H333.bin"
def tray334 : Tray := atlasData% "data/trays/H334.bin"
def tray335 : Tray := atlasData% "data/trays/H335.bin"
def tray336 : Tray := atlasData% "data/trays/H336.bin"
def tray337 : Tray := atlasData% "data/trays/H337.bin"
def tray338 : Tray := atlasData% "data/trays/H338.bin"
def tray339 : Tray := atlasData% "data/trays/H339.bin"
def band330 : Sheet := (combine 335 (combine 332 (combine 331 (fun _ => tray330) (fun _ => tray331)) (combine 333 (fun _ => tray332) (combine 334 (fun _ => tray333) (fun _ => tray334)))) (combine 337 (combine 336 (fun _ => tray335) (fun _ => tray336)) (combine 338 (fun _ => tray337) (combine 339 (fun _ => tray338) (fun _ => tray339)))))
theorem band330_correct : Proof 330 340 band330 := confirm (by native_decide)
#print axioms band330_correct
end L128.Bound23.Price.Atlas
