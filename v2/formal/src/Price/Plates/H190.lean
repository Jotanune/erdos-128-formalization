import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray190 : Tray := atlasData% "data/trays/H190.bin"
def tray191 : Tray := atlasData% "data/trays/H191.bin"
def tray192 : Tray := atlasData% "data/trays/H192.bin"
def tray193 : Tray := atlasData% "data/trays/H193.bin"
def tray194 : Tray := atlasData% "data/trays/H194.bin"
def tray195 : Tray := atlasData% "data/trays/H195.bin"
def tray196 : Tray := atlasData% "data/trays/H196.bin"
def tray197 : Tray := atlasData% "data/trays/H197.bin"
def tray198 : Tray := atlasData% "data/trays/H198.bin"
def tray199 : Tray := atlasData% "data/trays/H199.bin"
def band190 : Sheet := (combine 195 (combine 192 (combine 191 (fun _ => tray190) (fun _ => tray191)) (combine 193 (fun _ => tray192) (combine 194 (fun _ => tray193) (fun _ => tray194)))) (combine 197 (combine 196 (fun _ => tray195) (fun _ => tray196)) (combine 198 (fun _ => tray197) (combine 199 (fun _ => tray198) (fun _ => tray199)))))
theorem band190_correct : Proof 190 200 band190 := confirm (by native_decide)
#print axioms band190_correct
end L128.Bound23.Price.Atlas
