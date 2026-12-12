import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray270 : Tray := atlasData% "data/trays/H270.bin"
def tray271 : Tray := atlasData% "data/trays/H271.bin"
def tray272 : Tray := atlasData% "data/trays/H272.bin"
def tray273 : Tray := atlasData% "data/trays/H273.bin"
def tray274 : Tray := atlasData% "data/trays/H274.bin"
def tray275 : Tray := atlasData% "data/trays/H275.bin"
def tray276 : Tray := atlasData% "data/trays/H276.bin"
def tray277 : Tray := atlasData% "data/trays/H277.bin"
def tray278 : Tray := atlasData% "data/trays/H278.bin"
def tray279 : Tray := atlasData% "data/trays/H279.bin"
def band270 : Sheet := (combine 275 (combine 272 (combine 271 (fun _ => tray270) (fun _ => tray271)) (combine 273 (fun _ => tray272) (combine 274 (fun _ => tray273) (fun _ => tray274)))) (combine 277 (combine 276 (fun _ => tray275) (fun _ => tray276)) (combine 278 (fun _ => tray277) (combine 279 (fun _ => tray278) (fun _ => tray279)))))
theorem band270_correct : Proof 270 280 band270 := confirm (by native_decide)
#print axioms band270_correct
end L128.Bound23.Price.Atlas
