import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray130 : Tray := atlasData% "data/trays/H130.bin"
def tray131 : Tray := atlasData% "data/trays/H131.bin"
def tray132 : Tray := atlasData% "data/trays/H132.bin"
def tray133 : Tray := atlasData% "data/trays/H133.bin"
def tray134 : Tray := atlasData% "data/trays/H134.bin"
def tray135 : Tray := atlasData% "data/trays/H135.bin"
def tray136 : Tray := atlasData% "data/trays/H136.bin"
def tray137 : Tray := atlasData% "data/trays/H137.bin"
def tray138 : Tray := atlasData% "data/trays/H138.bin"
def tray139 : Tray := atlasData% "data/trays/H139.bin"
def band130 : Sheet := (combine 135 (combine 132 (combine 131 (fun _ => tray130) (fun _ => tray131)) (combine 133 (fun _ => tray132) (combine 134 (fun _ => tray133) (fun _ => tray134)))) (combine 137 (combine 136 (fun _ => tray135) (fun _ => tray136)) (combine 138 (fun _ => tray137) (combine 139 (fun _ => tray138) (fun _ => tray139)))))
theorem band130_correct : Proof 130 140 band130 := confirm (by native_decide)
#print axioms band130_correct
end L128.Bound23.Price.Atlas
