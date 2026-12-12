import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray220 : Tray := atlasData% "data/trays/H220.bin"
def tray221 : Tray := atlasData% "data/trays/H221.bin"
def tray222 : Tray := atlasData% "data/trays/H222.bin"
def tray223 : Tray := atlasData% "data/trays/H223.bin"
def tray224 : Tray := atlasData% "data/trays/H224.bin"
def tray225 : Tray := atlasData% "data/trays/H225.bin"
def tray226 : Tray := atlasData% "data/trays/H226.bin"
def tray227 : Tray := atlasData% "data/trays/H227.bin"
def tray228 : Tray := atlasData% "data/trays/H228.bin"
def tray229 : Tray := atlasData% "data/trays/H229.bin"
def band220 : Sheet := (combine 225 (combine 222 (combine 221 (fun _ => tray220) (fun _ => tray221)) (combine 223 (fun _ => tray222) (combine 224 (fun _ => tray223) (fun _ => tray224)))) (combine 227 (combine 226 (fun _ => tray225) (fun _ => tray226)) (combine 228 (fun _ => tray227) (combine 229 (fun _ => tray228) (fun _ => tray229)))))
theorem band220_correct : Proof 220 230 band220 := confirm (by native_decide)
#print axioms band220_correct
end L128.Bound23.Price.Atlas
