import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray290 : Tray := atlasData% "data/trays/H290.bin"
def tray291 : Tray := atlasData% "data/trays/H291.bin"
def tray292 : Tray := atlasData% "data/trays/H292.bin"
def tray293 : Tray := atlasData% "data/trays/H293.bin"
def tray294 : Tray := atlasData% "data/trays/H294.bin"
def tray295 : Tray := atlasData% "data/trays/H295.bin"
def tray296 : Tray := atlasData% "data/trays/H296.bin"
def tray297 : Tray := atlasData% "data/trays/H297.bin"
def tray298 : Tray := atlasData% "data/trays/H298.bin"
def tray299 : Tray := atlasData% "data/trays/H299.bin"
def band290 : Sheet := (combine 295 (combine 292 (combine 291 (fun _ => tray290) (fun _ => tray291)) (combine 293 (fun _ => tray292) (combine 294 (fun _ => tray293) (fun _ => tray294)))) (combine 297 (combine 296 (fun _ => tray295) (fun _ => tray296)) (combine 298 (fun _ => tray297) (combine 299 (fun _ => tray298) (fun _ => tray299)))))
theorem band290_correct : Proof 290 300 band290 := confirm (by native_decide)
#print axioms band290_correct
end L128.Bound23.Price.Atlas
