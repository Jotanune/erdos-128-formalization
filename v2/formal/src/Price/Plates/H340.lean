import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray340 : Tray := atlasData% "data/trays/H340.bin"
def tray341 : Tray := atlasData% "data/trays/H341.bin"
def tray342 : Tray := atlasData% "data/trays/H342.bin"
def tray343 : Tray := atlasData% "data/trays/H343.bin"
def tray344 : Tray := atlasData% "data/trays/H344.bin"
def tray345 : Tray := atlasData% "data/trays/H345.bin"
def tray346 : Tray := atlasData% "data/trays/H346.bin"
def tray347 : Tray := atlasData% "data/trays/H347.bin"
def tray348 : Tray := atlasData% "data/trays/H348.bin"
def tray349 : Tray := atlasData% "data/trays/H349.bin"
def band340 : Sheet := (combine 345 (combine 342 (combine 341 (fun _ => tray340) (fun _ => tray341)) (combine 343 (fun _ => tray342) (combine 344 (fun _ => tray343) (fun _ => tray344)))) (combine 347 (combine 346 (fun _ => tray345) (fun _ => tray346)) (combine 348 (fun _ => tray347) (combine 349 (fun _ => tray348) (fun _ => tray349)))))
theorem band340_correct : Proof 340 350 band340 := confirm (by native_decide)
#print axioms band340_correct
end L128.Bound23.Price.Atlas
