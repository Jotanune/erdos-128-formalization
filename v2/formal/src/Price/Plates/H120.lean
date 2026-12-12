import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray120 : Tray := atlasData% "data/trays/H120.bin"
def tray121 : Tray := atlasData% "data/trays/H121.bin"
def tray122 : Tray := atlasData% "data/trays/H122.bin"
def tray123 : Tray := atlasData% "data/trays/H123.bin"
def tray124 : Tray := atlasData% "data/trays/H124.bin"
def tray125 : Tray := atlasData% "data/trays/H125.bin"
def tray126 : Tray := atlasData% "data/trays/H126.bin"
def tray127 : Tray := atlasData% "data/trays/H127.bin"
def tray128 : Tray := atlasData% "data/trays/H128.bin"
def tray129 : Tray := atlasData% "data/trays/H129.bin"
def band120 : Sheet := (combine 125 (combine 122 (combine 121 (fun _ => tray120) (fun _ => tray121)) (combine 123 (fun _ => tray122) (combine 124 (fun _ => tray123) (fun _ => tray124)))) (combine 127 (combine 126 (fun _ => tray125) (fun _ => tray126)) (combine 128 (fun _ => tray127) (combine 129 (fun _ => tray128) (fun _ => tray129)))))
theorem band120_correct : Proof 120 130 band120 := confirm (by native_decide)
#print axioms band120_correct
end L128.Bound23.Price.Atlas
