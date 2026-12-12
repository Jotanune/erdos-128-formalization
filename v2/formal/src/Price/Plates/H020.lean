import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray020 : Tray := atlasData% "data/trays/H020.bin"
def tray021 : Tray := atlasData% "data/trays/H021.bin"
def tray022 : Tray := atlasData% "data/trays/H022.bin"
def tray023 : Tray := atlasData% "data/trays/H023.bin"
def tray024 : Tray := atlasData% "data/trays/H024.bin"
def tray025 : Tray := atlasData% "data/trays/H025.bin"
def tray026 : Tray := atlasData% "data/trays/H026.bin"
def tray027 : Tray := atlasData% "data/trays/H027.bin"
def tray028 : Tray := atlasData% "data/trays/H028.bin"
def tray029 : Tray := atlasData% "data/trays/H029.bin"
def band020 : Sheet := (combine 25 (combine 22 (combine 21 (fun _ => tray020) (fun _ => tray021)) (combine 23 (fun _ => tray022) (combine 24 (fun _ => tray023) (fun _ => tray024)))) (combine 27 (combine 26 (fun _ => tray025) (fun _ => tray026)) (combine 28 (fun _ => tray027) (combine 29 (fun _ => tray028) (fun _ => tray029)))))
theorem band020_correct : Proof 20 30 band020 := confirm (by native_decide)
#print axioms band020_correct
end L128.Bound23.Price.Atlas
