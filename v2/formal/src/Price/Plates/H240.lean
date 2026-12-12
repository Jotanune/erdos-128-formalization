import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray240 : Tray := atlasData% "data/trays/H240.bin"
def tray241 : Tray := atlasData% "data/trays/H241.bin"
def tray242 : Tray := atlasData% "data/trays/H242.bin"
def tray243 : Tray := atlasData% "data/trays/H243.bin"
def tray244 : Tray := atlasData% "data/trays/H244.bin"
def tray245 : Tray := atlasData% "data/trays/H245.bin"
def tray246 : Tray := atlasData% "data/trays/H246.bin"
def tray247 : Tray := atlasData% "data/trays/H247.bin"
def tray248 : Tray := atlasData% "data/trays/H248.bin"
def tray249 : Tray := atlasData% "data/trays/H249.bin"
def band240 : Sheet := (combine 245 (combine 242 (combine 241 (fun _ => tray240) (fun _ => tray241)) (combine 243 (fun _ => tray242) (combine 244 (fun _ => tray243) (fun _ => tray244)))) (combine 247 (combine 246 (fun _ => tray245) (fun _ => tray246)) (combine 248 (fun _ => tray247) (combine 249 (fun _ => tray248) (fun _ => tray249)))))
theorem band240_correct : Proof 240 250 band240 := confirm (by native_decide)
#print axioms band240_correct
end L128.Bound23.Price.Atlas
