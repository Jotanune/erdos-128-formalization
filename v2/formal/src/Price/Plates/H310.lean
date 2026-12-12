import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray310 : Tray := atlasData% "data/trays/H310.bin"
def tray311 : Tray := atlasData% "data/trays/H311.bin"
def tray312 : Tray := atlasData% "data/trays/H312.bin"
def tray313 : Tray := atlasData% "data/trays/H313.bin"
def tray314 : Tray := atlasData% "data/trays/H314.bin"
def tray315 : Tray := atlasData% "data/trays/H315.bin"
def tray316 : Tray := atlasData% "data/trays/H316.bin"
def tray317 : Tray := atlasData% "data/trays/H317.bin"
def tray318 : Tray := atlasData% "data/trays/H318.bin"
def tray319 : Tray := atlasData% "data/trays/H319.bin"
def band310 : Sheet := (combine 315 (combine 312 (combine 311 (fun _ => tray310) (fun _ => tray311)) (combine 313 (fun _ => tray312) (combine 314 (fun _ => tray313) (fun _ => tray314)))) (combine 317 (combine 316 (fun _ => tray315) (fun _ => tray316)) (combine 318 (fun _ => tray317) (combine 319 (fun _ => tray318) (fun _ => tray319)))))
theorem band310_correct : Proof 310 320 band310 := confirm (by native_decide)
#print axioms band310_correct
end L128.Bound23.Price.Atlas
