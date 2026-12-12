import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray380 : Tray := atlasData% "data/trays/H380.bin"
def tray381 : Tray := atlasData% "data/trays/H381.bin"
def tray382 : Tray := atlasData% "data/trays/H382.bin"
def tray383 : Tray := atlasData% "data/trays/H383.bin"
def tray384 : Tray := atlasData% "data/trays/H384.bin"
def tray385 : Tray := atlasData% "data/trays/H385.bin"
def tray386 : Tray := atlasData% "data/trays/H386.bin"
def tray387 : Tray := atlasData% "data/trays/H387.bin"
def tray388 : Tray := atlasData% "data/trays/H388.bin"
def tray389 : Tray := atlasData% "data/trays/H389.bin"
def band380 : Sheet := (combine 385 (combine 382 (combine 381 (fun _ => tray380) (fun _ => tray381)) (combine 383 (fun _ => tray382) (combine 384 (fun _ => tray383) (fun _ => tray384)))) (combine 387 (combine 386 (fun _ => tray385) (fun _ => tray386)) (combine 388 (fun _ => tray387) (combine 389 (fun _ => tray388) (fun _ => tray389)))))
theorem band380_correct : Proof 380 390 band380 := confirm (by native_decide)
#print axioms band380_correct
end L128.Bound23.Price.Atlas
