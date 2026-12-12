import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray250 : Tray := atlasData% "data/trays/H250.bin"
def tray251 : Tray := atlasData% "data/trays/H251.bin"
def tray252 : Tray := atlasData% "data/trays/H252.bin"
def tray253 : Tray := atlasData% "data/trays/H253.bin"
def tray254 : Tray := atlasData% "data/trays/H254.bin"
def tray255 : Tray := atlasData% "data/trays/H255.bin"
def tray256 : Tray := atlasData% "data/trays/H256.bin"
def tray257 : Tray := atlasData% "data/trays/H257.bin"
def tray258 : Tray := atlasData% "data/trays/H258.bin"
def tray259 : Tray := atlasData% "data/trays/H259.bin"
def band250 : Sheet := (combine 255 (combine 252 (combine 251 (fun _ => tray250) (fun _ => tray251)) (combine 253 (fun _ => tray252) (combine 254 (fun _ => tray253) (fun _ => tray254)))) (combine 257 (combine 256 (fun _ => tray255) (fun _ => tray256)) (combine 258 (fun _ => tray257) (combine 259 (fun _ => tray258) (fun _ => tray259)))))
theorem band250_correct : Proof 250 260 band250 := confirm (by native_decide)
#print axioms band250_correct
end L128.Bound23.Price.Atlas
