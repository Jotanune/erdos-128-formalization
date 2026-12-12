import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray060 : Tray := atlasData% "data/trays/H060.bin"
def tray061 : Tray := atlasData% "data/trays/H061.bin"
def tray062 : Tray := atlasData% "data/trays/H062.bin"
def tray063 : Tray := atlasData% "data/trays/H063.bin"
def tray064 : Tray := atlasData% "data/trays/H064.bin"
def tray065 : Tray := atlasData% "data/trays/H065.bin"
def tray066 : Tray := atlasData% "data/trays/H066.bin"
def tray067 : Tray := atlasData% "data/trays/H067.bin"
def tray068 : Tray := atlasData% "data/trays/H068.bin"
def tray069 : Tray := atlasData% "data/trays/H069.bin"
def band060 : Sheet := (combine 65 (combine 62 (combine 61 (fun _ => tray060) (fun _ => tray061)) (combine 63 (fun _ => tray062) (combine 64 (fun _ => tray063) (fun _ => tray064)))) (combine 67 (combine 66 (fun _ => tray065) (fun _ => tray066)) (combine 68 (fun _ => tray067) (combine 69 (fun _ => tray068) (fun _ => tray069)))))
theorem band060_correct : Proof 60 70 band060 := confirm (by native_decide)
#print axioms band060_correct
end L128.Bound23.Price.Atlas
