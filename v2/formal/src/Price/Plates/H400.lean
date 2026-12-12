import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray400 : Tray := atlasData% "data/trays/H400.bin"
def tray401 : Tray := atlasData% "data/trays/H401.bin"
def tray402 : Tray := atlasData% "data/trays/H402.bin"
def tray403 : Tray := atlasData% "data/trays/H403.bin"
def tray404 : Tray := atlasData% "data/trays/H404.bin"
def tray405 : Tray := atlasData% "data/trays/H405.bin"
def tray406 : Tray := atlasData% "data/trays/H406.bin"
def tray407 : Tray := atlasData% "data/trays/H407.bin"
def tray408 : Tray := atlasData% "data/trays/H408.bin"
def tray409 : Tray := atlasData% "data/trays/H409.bin"
def band400 : Sheet := (combine 405 (combine 402 (combine 401 (fun _ => tray400) (fun _ => tray401)) (combine 403 (fun _ => tray402) (combine 404 (fun _ => tray403) (fun _ => tray404)))) (combine 407 (combine 406 (fun _ => tray405) (fun _ => tray406)) (combine 408 (fun _ => tray407) (combine 409 (fun _ => tray408) (fun _ => tray409)))))
theorem band400_correct : Proof 400 410 band400 := confirm (by native_decide)
#print axioms band400_correct
end L128.Bound23.Price.Atlas
