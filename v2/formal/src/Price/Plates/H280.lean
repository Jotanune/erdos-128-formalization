import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray280 : Tray := atlasData% "data/trays/H280.bin"
def tray281 : Tray := atlasData% "data/trays/H281.bin"
def tray282 : Tray := atlasData% "data/trays/H282.bin"
def tray283 : Tray := atlasData% "data/trays/H283.bin"
def tray284 : Tray := atlasData% "data/trays/H284.bin"
def tray285 : Tray := atlasData% "data/trays/H285.bin"
def tray286 : Tray := atlasData% "data/trays/H286.bin"
def tray287 : Tray := atlasData% "data/trays/H287.bin"
def tray288 : Tray := atlasData% "data/trays/H288.bin"
def tray289 : Tray := atlasData% "data/trays/H289.bin"
def band280 : Sheet := (combine 285 (combine 282 (combine 281 (fun _ => tray280) (fun _ => tray281)) (combine 283 (fun _ => tray282) (combine 284 (fun _ => tray283) (fun _ => tray284)))) (combine 287 (combine 286 (fun _ => tray285) (fun _ => tray286)) (combine 288 (fun _ => tray287) (combine 289 (fun _ => tray288) (fun _ => tray289)))))
theorem band280_correct : Proof 280 290 band280 := confirm (by native_decide)
#print axioms band280_correct
end L128.Bound23.Price.Atlas
