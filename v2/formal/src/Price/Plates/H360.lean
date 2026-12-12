import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray360 : Tray := atlasData% "data/trays/H360.bin"
def tray361 : Tray := atlasData% "data/trays/H361.bin"
def tray362 : Tray := atlasData% "data/trays/H362.bin"
def tray363 : Tray := atlasData% "data/trays/H363.bin"
def tray364 : Tray := atlasData% "data/trays/H364.bin"
def tray365 : Tray := atlasData% "data/trays/H365.bin"
def tray366 : Tray := atlasData% "data/trays/H366.bin"
def tray367 : Tray := atlasData% "data/trays/H367.bin"
def tray368 : Tray := atlasData% "data/trays/H368.bin"
def tray369 : Tray := atlasData% "data/trays/H369.bin"
def band360 : Sheet := (combine 365 (combine 362 (combine 361 (fun _ => tray360) (fun _ => tray361)) (combine 363 (fun _ => tray362) (combine 364 (fun _ => tray363) (fun _ => tray364)))) (combine 367 (combine 366 (fun _ => tray365) (fun _ => tray366)) (combine 368 (fun _ => tray367) (combine 369 (fun _ => tray368) (fun _ => tray369)))))
theorem band360_correct : Proof 360 370 band360 := confirm (by native_decide)
#print axioms band360_correct
end L128.Bound23.Price.Atlas
