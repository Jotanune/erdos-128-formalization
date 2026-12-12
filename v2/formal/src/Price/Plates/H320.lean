import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray320 : Tray := atlasData% "data/trays/H320.bin"
def tray321 : Tray := atlasData% "data/trays/H321.bin"
def tray322 : Tray := atlasData% "data/trays/H322.bin"
def tray323 : Tray := atlasData% "data/trays/H323.bin"
def tray324 : Tray := atlasData% "data/trays/H324.bin"
def tray325 : Tray := atlasData% "data/trays/H325.bin"
def tray326 : Tray := atlasData% "data/trays/H326.bin"
def tray327 : Tray := atlasData% "data/trays/H327.bin"
def tray328 : Tray := atlasData% "data/trays/H328.bin"
def tray329 : Tray := atlasData% "data/trays/H329.bin"
def band320 : Sheet := (combine 325 (combine 322 (combine 321 (fun _ => tray320) (fun _ => tray321)) (combine 323 (fun _ => tray322) (combine 324 (fun _ => tray323) (fun _ => tray324)))) (combine 327 (combine 326 (fun _ => tray325) (fun _ => tray326)) (combine 328 (fun _ => tray327) (combine 329 (fun _ => tray328) (fun _ => tray329)))))
theorem band320_correct : Proof 320 330 band320 := confirm (by native_decide)
#print axioms band320_correct
end L128.Bound23.Price.Atlas
