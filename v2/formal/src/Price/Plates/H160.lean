import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray160 : Tray := atlasData% "data/trays/H160.bin"
def tray161 : Tray := atlasData% "data/trays/H161.bin"
def tray162 : Tray := atlasData% "data/trays/H162.bin"
def tray163 : Tray := atlasData% "data/trays/H163.bin"
def tray164 : Tray := atlasData% "data/trays/H164.bin"
def tray165 : Tray := atlasData% "data/trays/H165.bin"
def tray166 : Tray := atlasData% "data/trays/H166.bin"
def tray167 : Tray := atlasData% "data/trays/H167.bin"
def tray168 : Tray := atlasData% "data/trays/H168.bin"
def tray169 : Tray := atlasData% "data/trays/H169.bin"
def band160 : Sheet := (combine 165 (combine 162 (combine 161 (fun _ => tray160) (fun _ => tray161)) (combine 163 (fun _ => tray162) (combine 164 (fun _ => tray163) (fun _ => tray164)))) (combine 167 (combine 166 (fun _ => tray165) (fun _ => tray166)) (combine 168 (fun _ => tray167) (combine 169 (fun _ => tray168) (fun _ => tray169)))))
theorem band160_correct : Proof 160 170 band160 := confirm (by native_decide)
#print axioms band160_correct
end L128.Bound23.Price.Atlas
