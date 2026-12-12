import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray370 : Tray := atlasData% "data/trays/H370.bin"
def tray371 : Tray := atlasData% "data/trays/H371.bin"
def tray372 : Tray := atlasData% "data/trays/H372.bin"
def tray373 : Tray := atlasData% "data/trays/H373.bin"
def tray374 : Tray := atlasData% "data/trays/H374.bin"
def tray375 : Tray := atlasData% "data/trays/H375.bin"
def tray376 : Tray := atlasData% "data/trays/H376.bin"
def tray377 : Tray := atlasData% "data/trays/H377.bin"
def tray378 : Tray := atlasData% "data/trays/H378.bin"
def tray379 : Tray := atlasData% "data/trays/H379.bin"
def band370 : Sheet := (combine 375 (combine 372 (combine 371 (fun _ => tray370) (fun _ => tray371)) (combine 373 (fun _ => tray372) (combine 374 (fun _ => tray373) (fun _ => tray374)))) (combine 377 (combine 376 (fun _ => tray375) (fun _ => tray376)) (combine 378 (fun _ => tray377) (combine 379 (fun _ => tray378) (fun _ => tray379)))))
theorem band370_correct : Proof 370 380 band370 := confirm (by native_decide)
#print axioms band370_correct
end L128.Bound23.Price.Atlas
