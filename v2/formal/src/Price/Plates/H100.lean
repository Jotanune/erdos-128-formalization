import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray100 : Tray := atlasData% "data/trays/H100.bin"
def tray101 : Tray := atlasData% "data/trays/H101.bin"
def tray102 : Tray := atlasData% "data/trays/H102.bin"
def tray103 : Tray := atlasData% "data/trays/H103.bin"
def tray104 : Tray := atlasData% "data/trays/H104.bin"
def tray105 : Tray := atlasData% "data/trays/H105.bin"
def tray106 : Tray := atlasData% "data/trays/H106.bin"
def tray107 : Tray := atlasData% "data/trays/H107.bin"
def tray108 : Tray := atlasData% "data/trays/H108.bin"
def tray109 : Tray := atlasData% "data/trays/H109.bin"
def band100 : Sheet := (combine 105 (combine 102 (combine 101 (fun _ => tray100) (fun _ => tray101)) (combine 103 (fun _ => tray102) (combine 104 (fun _ => tray103) (fun _ => tray104)))) (combine 107 (combine 106 (fun _ => tray105) (fun _ => tray106)) (combine 108 (fun _ => tray107) (combine 109 (fun _ => tray108) (fun _ => tray109)))))
theorem band100_correct : Proof 100 110 band100 := confirm (by native_decide)
#print axioms band100_correct
end L128.Bound23.Price.Atlas
