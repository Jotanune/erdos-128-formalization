import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray200 : Tray := atlasData% "data/trays/H200.bin"
def tray201 : Tray := atlasData% "data/trays/H201.bin"
def tray202 : Tray := atlasData% "data/trays/H202.bin"
def tray203 : Tray := atlasData% "data/trays/H203.bin"
def tray204 : Tray := atlasData% "data/trays/H204.bin"
def tray205 : Tray := atlasData% "data/trays/H205.bin"
def tray206 : Tray := atlasData% "data/trays/H206.bin"
def tray207 : Tray := atlasData% "data/trays/H207.bin"
def tray208 : Tray := atlasData% "data/trays/H208.bin"
def tray209 : Tray := atlasData% "data/trays/H209.bin"
def band200 : Sheet := (combine 205 (combine 202 (combine 201 (fun _ => tray200) (fun _ => tray201)) (combine 203 (fun _ => tray202) (combine 204 (fun _ => tray203) (fun _ => tray204)))) (combine 207 (combine 206 (fun _ => tray205) (fun _ => tray206)) (combine 208 (fun _ => tray207) (combine 209 (fun _ => tray208) (fun _ => tray209)))))
theorem band200_correct : Proof 200 210 band200 := confirm (by native_decide)
#print axioms band200_correct
end L128.Bound23.Price.Atlas
