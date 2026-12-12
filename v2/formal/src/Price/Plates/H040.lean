import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray040 : Tray := atlasData% "data/trays/H040.bin"
def tray041 : Tray := atlasData% "data/trays/H041.bin"
def tray042 : Tray := atlasData% "data/trays/H042.bin"
def tray043 : Tray := atlasData% "data/trays/H043.bin"
def tray044 : Tray := atlasData% "data/trays/H044.bin"
def tray045 : Tray := atlasData% "data/trays/H045.bin"
def tray046 : Tray := atlasData% "data/trays/H046.bin"
def tray047 : Tray := atlasData% "data/trays/H047.bin"
def tray048 : Tray := atlasData% "data/trays/H048.bin"
def tray049 : Tray := atlasData% "data/trays/H049.bin"
def band040 : Sheet := (combine 45 (combine 42 (combine 41 (fun _ => tray040) (fun _ => tray041)) (combine 43 (fun _ => tray042) (combine 44 (fun _ => tray043) (fun _ => tray044)))) (combine 47 (combine 46 (fun _ => tray045) (fun _ => tray046)) (combine 48 (fun _ => tray047) (combine 49 (fun _ => tray048) (fun _ => tray049)))))
theorem band040_correct : Proof 40 50 band040 := confirm (by native_decide)
#print axioms band040_correct
end L128.Bound23.Price.Atlas
