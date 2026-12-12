import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray390 : Tray := atlasData% "data/trays/H390.bin"
def tray391 : Tray := atlasData% "data/trays/H391.bin"
def tray392 : Tray := atlasData% "data/trays/H392.bin"
def tray393 : Tray := atlasData% "data/trays/H393.bin"
def tray394 : Tray := atlasData% "data/trays/H394.bin"
def tray395 : Tray := atlasData% "data/trays/H395.bin"
def tray396 : Tray := atlasData% "data/trays/H396.bin"
def tray397 : Tray := atlasData% "data/trays/H397.bin"
def tray398 : Tray := atlasData% "data/trays/H398.bin"
def tray399 : Tray := atlasData% "data/trays/H399.bin"
def band390 : Sheet := (combine 395 (combine 392 (combine 391 (fun _ => tray390) (fun _ => tray391)) (combine 393 (fun _ => tray392) (combine 394 (fun _ => tray393) (fun _ => tray394)))) (combine 397 (combine 396 (fun _ => tray395) (fun _ => tray396)) (combine 398 (fun _ => tray397) (combine 399 (fun _ => tray398) (fun _ => tray399)))))
theorem band390_correct : Proof 390 400 band390 := confirm (by native_decide)
#print axioms band390_correct
end L128.Bound23.Price.Atlas
