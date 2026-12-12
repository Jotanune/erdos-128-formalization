import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray010 : Tray := atlasData% "data/trays/H010.bin"
def tray011 : Tray := atlasData% "data/trays/H011.bin"
def tray012 : Tray := atlasData% "data/trays/H012.bin"
def tray013 : Tray := atlasData% "data/trays/H013.bin"
def tray014 : Tray := atlasData% "data/trays/H014.bin"
def tray015 : Tray := atlasData% "data/trays/H015.bin"
def tray016 : Tray := atlasData% "data/trays/H016.bin"
def tray017 : Tray := atlasData% "data/trays/H017.bin"
def tray018 : Tray := atlasData% "data/trays/H018.bin"
def tray019 : Tray := atlasData% "data/trays/H019.bin"
def band010 : Sheet := (combine 15 (combine 12 (combine 11 (fun _ => tray010) (fun _ => tray011)) (combine 13 (fun _ => tray012) (combine 14 (fun _ => tray013) (fun _ => tray014)))) (combine 17 (combine 16 (fun _ => tray015) (fun _ => tray016)) (combine 18 (fun _ => tray017) (combine 19 (fun _ => tray018) (fun _ => tray019)))))
theorem band010_correct : Proof 10 20 band010 := confirm (by native_decide)
#print axioms band010_correct
end L128.Bound23.Price.Atlas
