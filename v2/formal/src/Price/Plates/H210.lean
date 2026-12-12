import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray210 : Tray := atlasData% "data/trays/H210.bin"
def tray211 : Tray := atlasData% "data/trays/H211.bin"
def tray212 : Tray := atlasData% "data/trays/H212.bin"
def tray213 : Tray := atlasData% "data/trays/H213.bin"
def tray214 : Tray := atlasData% "data/trays/H214.bin"
def tray215 : Tray := atlasData% "data/trays/H215.bin"
def tray216 : Tray := atlasData% "data/trays/H216.bin"
def tray217 : Tray := atlasData% "data/trays/H217.bin"
def tray218 : Tray := atlasData% "data/trays/H218.bin"
def tray219 : Tray := atlasData% "data/trays/H219.bin"
def band210 : Sheet := (combine 215 (combine 212 (combine 211 (fun _ => tray210) (fun _ => tray211)) (combine 213 (fun _ => tray212) (combine 214 (fun _ => tray213) (fun _ => tray214)))) (combine 217 (combine 216 (fun _ => tray215) (fun _ => tray216)) (combine 218 (fun _ => tray217) (combine 219 (fun _ => tray218) (fun _ => tray219)))))
theorem band210_correct : Proof 210 220 band210 := confirm (by native_decide)
#print axioms band210_correct
end L128.Bound23.Price.Atlas
