import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray150 : Tray := atlasData% "data/trays/H150.bin"
def tray151 : Tray := atlasData% "data/trays/H151.bin"
def tray152 : Tray := atlasData% "data/trays/H152.bin"
def tray153 : Tray := atlasData% "data/trays/H153.bin"
def tray154 : Tray := atlasData% "data/trays/H154.bin"
def tray155 : Tray := atlasData% "data/trays/H155.bin"
def tray156 : Tray := atlasData% "data/trays/H156.bin"
def tray157 : Tray := atlasData% "data/trays/H157.bin"
def tray158 : Tray := atlasData% "data/trays/H158.bin"
def tray159 : Tray := atlasData% "data/trays/H159.bin"
def band150 : Sheet := (combine 155 (combine 152 (combine 151 (fun _ => tray150) (fun _ => tray151)) (combine 153 (fun _ => tray152) (combine 154 (fun _ => tray153) (fun _ => tray154)))) (combine 157 (combine 156 (fun _ => tray155) (fun _ => tray156)) (combine 158 (fun _ => tray157) (combine 159 (fun _ => tray158) (fun _ => tray159)))))
theorem band150_correct : Proof 150 160 band150 := confirm (by native_decide)
#print axioms band150_correct
end L128.Bound23.Price.Atlas
