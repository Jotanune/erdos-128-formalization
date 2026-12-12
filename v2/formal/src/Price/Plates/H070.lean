import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray070 : Tray := atlasData% "data/trays/H070.bin"
def tray071 : Tray := atlasData% "data/trays/H071.bin"
def tray072 : Tray := atlasData% "data/trays/H072.bin"
def tray073 : Tray := atlasData% "data/trays/H073.bin"
def tray074 : Tray := atlasData% "data/trays/H074.bin"
def tray075 : Tray := atlasData% "data/trays/H075.bin"
def tray076 : Tray := atlasData% "data/trays/H076.bin"
def tray077 : Tray := atlasData% "data/trays/H077.bin"
def tray078 : Tray := atlasData% "data/trays/H078.bin"
def tray079 : Tray := atlasData% "data/trays/H079.bin"
def band070 : Sheet := (combine 75 (combine 72 (combine 71 (fun _ => tray070) (fun _ => tray071)) (combine 73 (fun _ => tray072) (combine 74 (fun _ => tray073) (fun _ => tray074)))) (combine 77 (combine 76 (fun _ => tray075) (fun _ => tray076)) (combine 78 (fun _ => tray077) (combine 79 (fun _ => tray078) (fun _ => tray079)))))
theorem band070_correct : Proof 70 80 band070 := confirm (by native_decide)
#print axioms band070_correct
end L128.Bound23.Price.Atlas
