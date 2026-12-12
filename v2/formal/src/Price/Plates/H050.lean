import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray050 : Tray := atlasData% "data/trays/H050.bin"
def tray051 : Tray := atlasData% "data/trays/H051.bin"
def tray052 : Tray := atlasData% "data/trays/H052.bin"
def tray053 : Tray := atlasData% "data/trays/H053.bin"
def tray054 : Tray := atlasData% "data/trays/H054.bin"
def tray055 : Tray := atlasData% "data/trays/H055.bin"
def tray056 : Tray := atlasData% "data/trays/H056.bin"
def tray057 : Tray := atlasData% "data/trays/H057.bin"
def tray058 : Tray := atlasData% "data/trays/H058.bin"
def tray059 : Tray := atlasData% "data/trays/H059.bin"
def band050 : Sheet := (combine 55 (combine 52 (combine 51 (fun _ => tray050) (fun _ => tray051)) (combine 53 (fun _ => tray052) (combine 54 (fun _ => tray053) (fun _ => tray054)))) (combine 57 (combine 56 (fun _ => tray055) (fun _ => tray056)) (combine 58 (fun _ => tray057) (combine 59 (fun _ => tray058) (fun _ => tray059)))))
theorem band050_correct : Proof 50 60 band050 := confirm (by native_decide)
#print axioms band050_correct
end L128.Bound23.Price.Atlas
