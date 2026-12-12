import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray140 : Tray := atlasData% "data/trays/H140.bin"
def tray141 : Tray := atlasData% "data/trays/H141.bin"
def tray142 : Tray := atlasData% "data/trays/H142.bin"
def tray143 : Tray := atlasData% "data/trays/H143.bin"
def tray144 : Tray := atlasData% "data/trays/H144.bin"
def tray145 : Tray := atlasData% "data/trays/H145.bin"
def tray146 : Tray := atlasData% "data/trays/H146.bin"
def tray147 : Tray := atlasData% "data/trays/H147.bin"
def tray148 : Tray := atlasData% "data/trays/H148.bin"
def tray149 : Tray := atlasData% "data/trays/H149.bin"
def band140 : Sheet := (combine 145 (combine 142 (combine 141 (fun _ => tray140) (fun _ => tray141)) (combine 143 (fun _ => tray142) (combine 144 (fun _ => tray143) (fun _ => tray144)))) (combine 147 (combine 146 (fun _ => tray145) (fun _ => tray146)) (combine 148 (fun _ => tray147) (combine 149 (fun _ => tray148) (fun _ => tray149)))))
theorem band140_correct : Proof 140 150 band140 := confirm (by native_decide)
#print axioms band140_correct
end L128.Bound23.Price.Atlas
