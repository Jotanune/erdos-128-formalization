import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray030 : Tray := atlasData% "data/trays/H030.bin"
def tray031 : Tray := atlasData% "data/trays/H031.bin"
def tray032 : Tray := atlasData% "data/trays/H032.bin"
def tray033 : Tray := atlasData% "data/trays/H033.bin"
def tray034 : Tray := atlasData% "data/trays/H034.bin"
def tray035 : Tray := atlasData% "data/trays/H035.bin"
def tray036 : Tray := atlasData% "data/trays/H036.bin"
def tray037 : Tray := atlasData% "data/trays/H037.bin"
def tray038 : Tray := atlasData% "data/trays/H038.bin"
def tray039 : Tray := atlasData% "data/trays/H039.bin"
def band030 : Sheet := (combine 35 (combine 32 (combine 31 (fun _ => tray030) (fun _ => tray031)) (combine 33 (fun _ => tray032) (combine 34 (fun _ => tray033) (fun _ => tray034)))) (combine 37 (combine 36 (fun _ => tray035) (fun _ => tray036)) (combine 38 (fun _ => tray037) (combine 39 (fun _ => tray038) (fun _ => tray039)))))
theorem band030_correct : Proof 30 40 band030 := confirm (by native_decide)
#print axioms band030_correct
end L128.Bound23.Price.Atlas
