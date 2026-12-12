import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray000 : Tray := atlasData% "data/trays/H000.bin"
def tray001 : Tray := atlasData% "data/trays/H001.bin"
def tray002 : Tray := atlasData% "data/trays/H002.bin"
def tray003 : Tray := atlasData% "data/trays/H003.bin"
def tray004 : Tray := atlasData% "data/trays/H004.bin"
def tray005 : Tray := atlasData% "data/trays/H005.bin"
def tray006 : Tray := atlasData% "data/trays/H006.bin"
def tray007 : Tray := atlasData% "data/trays/H007.bin"
def tray008 : Tray := atlasData% "data/trays/H008.bin"
def tray009 : Tray := atlasData% "data/trays/H009.bin"
def band000 : Sheet := (combine 5 (combine 2 (combine 1 (fun _ => tray000) (fun _ => tray001)) (combine 3 (fun _ => tray002) (combine 4 (fun _ => tray003) (fun _ => tray004)))) (combine 7 (combine 6 (fun _ => tray005) (fun _ => tray006)) (combine 8 (fun _ => tray007) (combine 9 (fun _ => tray008) (fun _ => tray009)))))
theorem band000_correct : Proof 0 10 band000 := confirm (by native_decide)
#print axioms band000_correct
end L128.Bound23.Price.Atlas
