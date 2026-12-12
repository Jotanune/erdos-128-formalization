import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray260 : Tray := atlasData% "data/trays/H260.bin"
def tray261 : Tray := atlasData% "data/trays/H261.bin"
def tray262 : Tray := atlasData% "data/trays/H262.bin"
def tray263 : Tray := atlasData% "data/trays/H263.bin"
def tray264 : Tray := atlasData% "data/trays/H264.bin"
def tray265 : Tray := atlasData% "data/trays/H265.bin"
def tray266 : Tray := atlasData% "data/trays/H266.bin"
def tray267 : Tray := atlasData% "data/trays/H267.bin"
def tray268 : Tray := atlasData% "data/trays/H268.bin"
def tray269 : Tray := atlasData% "data/trays/H269.bin"
def band260 : Sheet := (combine 265 (combine 262 (combine 261 (fun _ => tray260) (fun _ => tray261)) (combine 263 (fun _ => tray262) (combine 264 (fun _ => tray263) (fun _ => tray264)))) (combine 267 (combine 266 (fun _ => tray265) (fun _ => tray266)) (combine 268 (fun _ => tray267) (combine 269 (fun _ => tray268) (fun _ => tray269)))))
theorem band260_correct : Proof 260 270 band260 := confirm (by native_decide)
#print axioms band260_correct
end L128.Bound23.Price.Atlas
