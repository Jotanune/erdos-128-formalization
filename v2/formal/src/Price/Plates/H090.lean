import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray090 : Tray := atlasData% "data/trays/H090.bin"
def tray091 : Tray := atlasData% "data/trays/H091.bin"
def tray092 : Tray := atlasData% "data/trays/H092.bin"
def tray093 : Tray := atlasData% "data/trays/H093.bin"
def tray094 : Tray := atlasData% "data/trays/H094.bin"
def tray095 : Tray := atlasData% "data/trays/H095.bin"
def tray096 : Tray := atlasData% "data/trays/H096.bin"
def tray097 : Tray := atlasData% "data/trays/H097.bin"
def tray098 : Tray := atlasData% "data/trays/H098.bin"
def tray099 : Tray := atlasData% "data/trays/H099.bin"
def band090 : Sheet := (combine 95 (combine 92 (combine 91 (fun _ => tray090) (fun _ => tray091)) (combine 93 (fun _ => tray092) (combine 94 (fun _ => tray093) (fun _ => tray094)))) (combine 97 (combine 96 (fun _ => tray095) (fun _ => tray096)) (combine 98 (fun _ => tray097) (combine 99 (fun _ => tray098) (fun _ => tray099)))))
theorem band090_correct : Proof 90 100 band090 := confirm (by native_decide)
#print axioms band090_correct
end L128.Bound23.Price.Atlas
