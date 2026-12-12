import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray350 : Tray := atlasData% "data/trays/H350.bin"
def tray351 : Tray := atlasData% "data/trays/H351.bin"
def tray352 : Tray := atlasData% "data/trays/H352.bin"
def tray353 : Tray := atlasData% "data/trays/H353.bin"
def tray354 : Tray := atlasData% "data/trays/H354.bin"
def tray355 : Tray := atlasData% "data/trays/H355.bin"
def tray356 : Tray := atlasData% "data/trays/H356.bin"
def tray357 : Tray := atlasData% "data/trays/H357.bin"
def tray358 : Tray := atlasData% "data/trays/H358.bin"
def tray359 : Tray := atlasData% "data/trays/H359.bin"
def band350 : Sheet := (combine 355 (combine 352 (combine 351 (fun _ => tray350) (fun _ => tray351)) (combine 353 (fun _ => tray352) (combine 354 (fun _ => tray353) (fun _ => tray354)))) (combine 357 (combine 356 (fun _ => tray355) (fun _ => tray356)) (combine 358 (fun _ => tray357) (combine 359 (fun _ => tray358) (fun _ => tray359)))))
theorem band350_correct : Proof 350 360 band350 := confirm (by native_decide)
#print axioms band350_correct
end L128.Bound23.Price.Atlas
