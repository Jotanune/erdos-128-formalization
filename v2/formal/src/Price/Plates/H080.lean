import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray080 : Tray := atlasData% "data/trays/H080.bin"
def tray081 : Tray := atlasData% "data/trays/H081.bin"
def tray082 : Tray := atlasData% "data/trays/H082.bin"
def tray083 : Tray := atlasData% "data/trays/H083.bin"
def tray084 : Tray := atlasData% "data/trays/H084.bin"
def tray085 : Tray := atlasData% "data/trays/H085.bin"
def tray086 : Tray := atlasData% "data/trays/H086.bin"
def tray087 : Tray := atlasData% "data/trays/H087.bin"
def tray088 : Tray := atlasData% "data/trays/H088.bin"
def tray089 : Tray := atlasData% "data/trays/H089.bin"
def band080 : Sheet := (combine 85 (combine 82 (combine 81 (fun _ => tray080) (fun _ => tray081)) (combine 83 (fun _ => tray082) (combine 84 (fun _ => tray083) (fun _ => tray084)))) (combine 87 (combine 86 (fun _ => tray085) (fun _ => tray086)) (combine 88 (fun _ => tray087) (combine 89 (fun _ => tray088) (fun _ => tray089)))))
theorem band080_correct : Proof 80 90 band080 := confirm (by native_decide)
#print axioms band080_correct
end L128.Bound23.Price.Atlas
