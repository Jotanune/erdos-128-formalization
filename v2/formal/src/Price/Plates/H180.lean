import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray180 : Tray := atlasData% "data/trays/H180.bin"
def tray181 : Tray := atlasData% "data/trays/H181.bin"
def tray182 : Tray := atlasData% "data/trays/H182.bin"
def tray183 : Tray := atlasData% "data/trays/H183.bin"
def tray184 : Tray := atlasData% "data/trays/H184.bin"
def tray185 : Tray := atlasData% "data/trays/H185.bin"
def tray186 : Tray := atlasData% "data/trays/H186.bin"
def tray187 : Tray := atlasData% "data/trays/H187.bin"
def tray188 : Tray := atlasData% "data/trays/H188.bin"
def tray189 : Tray := atlasData% "data/trays/H189.bin"
def band180 : Sheet := (combine 185 (combine 182 (combine 181 (fun _ => tray180) (fun _ => tray181)) (combine 183 (fun _ => tray182) (combine 184 (fun _ => tray183) (fun _ => tray184)))) (combine 187 (combine 186 (fun _ => tray185) (fun _ => tray186)) (combine 188 (fun _ => tray187) (combine 189 (fun _ => tray188) (fun _ => tray189)))))
theorem band180_correct : Proof 180 190 band180 := confirm (by native_decide)
#print axioms band180_correct
end L128.Bound23.Price.Atlas
